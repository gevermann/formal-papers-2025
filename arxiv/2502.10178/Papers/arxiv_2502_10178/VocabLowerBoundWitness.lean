module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Bondaschi, Nived Rajaraman, Xiuying
   Wei, Kannan Ramchandran, Razvan Pascanu, Caglar Gulcehre, Michael Gastpar, Ashok Vardhan
   Makkuva, "From Markov to Laplace: How Mamba In-Context Learns Markov Chains",
   arXiv:2502.10178 (v2), https://arxiv.org/abs/2502.10178v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10178.VocabConcentration
public import Papers.arxiv_2502_10178.VocabWitnessMachine

/-!
# Explicit Witness for General-Vocabulary Finite-State Recurrent Lower Bound

Constructs an explicit finite-state time-varying recurrent architecture `(h, g, s₀)` over `Fin S`
satisfying `VocabFiniteStateRecurrentHighProbConvergence S k β ε hS h g s₀` for arbitrary `0 < S`,
`1 ≤ k`, `0 < β`, and `0 < ε`, establishing joint non-vacuity of the hypotheses in
`vocab_recurrent_card_state_lower_bound` and `vocab_recurrent_lower_bound_high_prob`
(`appendix.tex:496` Remark) in `Papers/arxiv_2502_10178/VocabLowerBound.lean`.

## Main declarations

- `vocabBlockWeightSeq`, `vocabOrderKSeqPMF_prefix_eq`, `vocabOrderKSeqPMF_subblock_le`:
  conditional block transition weights and subblock `vocabOrderKSeqPMF` marginalization bounds.
- `vocabSubblock_prob_bounds`: conditional hitting probability bounds for length-`M * (k + 1)`
  first-visit probe blocks over `Fin S`.
- `vocabEpoch_committed_bad_le`: epoch-end failure probability bound for the `Fin S` witness
  machine over `(Fin k → Fin S) × Fin S × Fin (B - 1)`.
- `vocabDirichletKernelPriorK_tail_le`: arbitrary-`β` Dirichlet tail bound via continuity from
  above.
- `exists_high_prob_vocabFiniteStateRecurrent_witness` and
  `exists_nonvacuous_vocab_recurrent_lower_bound_hypotheses`: joint non-vacuity witness theorems.
-/

public section

namespace Papers.arxiv_2502_10178

open MeasureTheory ProbabilityTheory

/-! ### Conditional block transition weights and subblock marginalization -/

/-- Conditional transition weight of a length-`n` `Fin S`-block starting from context `ctx`. -/
noncomputable def vocabBlockWeightSeq {S k : ℕ}
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (ctx : Fin k → Fin S) :
    (n : ℕ) → (Fin n → Fin S) → ℝ
  | 0, _ => 1
  | n + 1, z =>
    vocabSimplexWeight S (P ctx) (z 0) *
      vocabBlockWeightSeq P (vocabShiftContext ctx (z 0)) n (fun i : Fin n ↦ z i.succ)

/-- Base case of `vocabBlockWeightSeq` on an empty block. -/
@[simp] lemma vocabBlockWeightSeq_zero {S k : ℕ}
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (ctx : Fin k → Fin S)
    (z : Fin 0 → Fin S) : vocabBlockWeightSeq P ctx 0 z = 1 := by rfl

/-- Step equation of `vocabBlockWeightSeq` on a nonempty block. -/
lemma vocabBlockWeightSeq_succ {S k : ℕ}
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (ctx : Fin k → Fin S) (n : ℕ)
    (z : Fin (n + 1) → Fin S) :
    vocabBlockWeightSeq P ctx (n + 1) z =
      vocabSimplexWeight S (P ctx) (z 0) *
        vocabBlockWeightSeq P (vocabShiftContext ctx (z 0)) n (fun i : Fin n ↦ z i.succ) := by
  rfl

private def vocabConsSeq {S n : ℕ} (b : Fin S) (z : Fin n → Fin S) : Fin (n + 1) → Fin S :=
  fun i ↦ if _ : i.1 = 0 then b else z ⟨i.1 - 1, by omega⟩

private def vocabConsEquiv (S n : ℕ) : (Fin (n + 1) → Fin S) ≃ Fin S × (Fin n → Fin S) where
  toFun z := (z 0, fun i ↦ z i.succ)
  invFun p := vocabConsSeq p.1 p.2
  left_inv z := by
    funext i; dsimp [vocabConsSeq]; split_ifs with h0
    · exact congrArg z (Fin.ext h0.symm)
    · exact congrArg z (Fin.ext (by dsimp; omega))
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)

private def vocabPrefixOf {S : ℕ} (a b : ℕ) (x : Fin (a + b) → Fin S) : Fin a → Fin S :=
  fun i ↦ x ⟨i.1, by omega⟩

private def vocabSuffixOf {S : ℕ} (a b : ℕ) (x : Fin (a + b) → Fin S) : Fin b → Fin S :=
  fun j ↦ x ⟨a + j.1, by omega⟩

private lemma vocabAppendSeq_prefix_suffix {S : ℕ} (a b : ℕ) (x : Fin (a + b) → Fin S) :
    vocabAppendSeq (vocabPrefixOf a b x) (vocabSuffixOf a b x) = x := by
  funext i; rw [vocabAppendSeq_apply]; split_ifs
  · rfl
  · exact congrArg x (Fin.ext (by dsimp [vocabSuffixOf]; omega))

private lemma vocabPrefixOf_appendSeq {S a b : ℕ} (u : Fin a → Fin S) (v : Fin b → Fin S) :
    vocabPrefixOf a b (vocabAppendSeq u v) = u := funext fun i ↦ by
  dsimp [vocabPrefixOf]; rw [vocabAppendSeq_apply, dite_eq_left i.2]

private lemma vocabSuffixOf_appendSeq {S a b : ℕ} (u : Fin a → Fin S) (v : Fin b → Fin S) :
    vocabSuffixOf a b (vocabAppendSeq u v) = v := funext fun j ↦ by
  dsimp [vocabSuffixOf]; rw [vocabAppendSeq_apply, dite_eq_right (by dsimp; omega)]
  exact congrArg v (Fin.ext (by dsimp; omega))

private lemma vocabShiftContextN_cons {S k n : ℕ} (ctx : Fin k → Fin S)
    (z : Fin (n + 1) → Fin S) :
    vocabShiftContextN ctx (n + 1) z =
      vocabShiftContextN (vocabShiftContext ctx (z 0)) n (fun i : Fin n ↦ z i.succ) := by
  induction n with
  | zero =>
    rw [vocabShiftContextN_zero]
    have h0 : (fun i : Fin 0 ↦ z i.castSucc) = (fun _ : Fin 0 ↦ z 0) := funext fun i ↦ i.elim0
    rw [vocabShiftContextN_succ, h0, vocabShiftContextN_zero]; rfl
  | succ n ih => rw [vocabShiftContextN_succ, ih (fun i ↦ z i.castSucc),
    vocabShiftContextN_succ]; rfl

private lemma vocabShiftContextN_self {S k : ℕ} (ctx u : Fin k → Fin S) :
    vocabShiftContextN ctx k u = u := by
  rw [vocabShiftContextN_ge le_rfl]; funext j; rw [vocabLastContext_apply]
  exact congrArg u (Fin.ext (by dsimp; omega))

private lemma vocabBlockWeightSeq_eq_prod {S k : ℕ}
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) :
    ∀ (n : ℕ) (ctx : Fin k → Fin S) (z : Fin n → Fin S),
      vocabBlockWeightSeq P ctx n z =
        ∏ j : Fin n, vocabSimplexWeight S
          (P (vocabShiftContextN ctx j.1 (fun r : Fin j.1 ↦ z ⟨r.1, by omega⟩))) (z j)
  | 0, _, _ => by simp [vocabBlockWeightSeq]
  | n + 1, ctx, z => by
    rw [vocabBlockWeightSeq_succ, Fin.prod_univ_succ]; congr 1
    · congr 2; exact (vocabShiftContextN_zero _ _).symm
    · rw [vocabBlockWeightSeq_eq_prod P n (vocabShiftContext ctx (z 0)) (fun i : Fin n ↦ z i.succ)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change vocabSimplexWeight S (P (vocabShiftContextN (vocabShiftContext ctx (z 0)) j.1 _)) _ =
        vocabSimplexWeight S (P (vocabShiftContextN ctx (j.1 + 1)
          (fun r : Fin (j.1 + 1) ↦ z ⟨r.1, by omega⟩))) (z j.succ)
      rw [vocabShiftContextN_cons]; rfl

private lemma vocabOrderKSeqWeight_append_block {S k t₀ : ℕ} (hkt₀ : k ≤ t₀)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (y : Fin t₀ → Fin S) (n : ℕ) (z : Fin n → Fin S) :
    vocabOrderKSeqWeight S k ν P (t₀ + n) (vocabAppendSeq y z) =
      vocabOrderKSeqWeight S k ν P t₀ y *
        vocabBlockWeightSeq P (vocabLastContext S k t₀ hkt₀ y) n z := by
  rw [vocabOrderKSeqWeight_appendSeq hkt₀ ν P y z, vocabBlockWeightSeq_eq_prod]

private lemma vocabBlockWeightSeq_nonneg {S k : ℕ}
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) :
    ∀ (n : ℕ) (ctx : Fin k → Fin S) (z : Fin n → Fin S), 0 ≤ vocabBlockWeightSeq P ctx n z
  | 0, _, _ => by simp
  | n + 1, _, _ => mul_nonneg (vocabSimplexWeight_nonneg _ _ _) (vocabBlockWeightSeq_nonneg P n _ _)

private lemma sum_vocabBlockWeightSeq_cons {S k : ℕ}
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (ctx : Fin k → Fin S) (n : ℕ)
    (f : (Fin (n + 1) → Fin S) → ℝ) :
    ∑ z : Fin (n + 1) → Fin S, vocabBlockWeightSeq P ctx (n + 1) z * f z =
      ∑ sym : Fin S, vocabSimplexWeight S (P ctx) sym *
        ∑ z' : Fin n → Fin S,
          vocabBlockWeightSeq P (vocabShiftContext ctx sym) n z' * f (vocabConsSeq sym z') := by
  rw [← Equiv.sum_comp (vocabConsEquiv S n).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sym _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  change (vocabSimplexWeight S (P ctx) sym *
    vocabBlockWeightSeq P (vocabShiftContext ctx sym) n z') * f (vocabConsSeq sym z') = _
  rw [mul_assoc]

private lemma sum_vocabBlockWeightSeq {S k : ℕ} (hS : 0 < S)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) :
    ∀ (n : ℕ) (ctx : Fin k → Fin S), ∑ z : Fin n → Fin S, vocabBlockWeightSeq P ctx n z = 1
  | 0, _ => by simp
  | n + 1, ctx => by
    have h1 := sum_vocabBlockWeightSeq_cons P ctx n (fun _ ↦ 1)
    simp_rw [mul_one, sum_vocabBlockWeightSeq hS P n _, mul_one, vocabSimplexWeight_sum hS] at h1
    exact h1

private lemma sum_vocabBlockWeightSeq_cast {S k a b : ℕ} (hab : a = b)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (ctx : Fin k → Fin S)
    (f : (Fin a → Fin S) → ℝ) :
    ∑ z : Fin a → Fin S, vocabBlockWeightSeq P ctx a z * f z =
      ∑ z : Fin b → Fin S, vocabBlockWeightSeq P ctx b z * f (fun i ↦ z (Fin.cast hab i)) := by
  subst hab; rfl

private lemma sum_vocabBlockWeightSeq_add {S k : ℕ}
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) :
    ∀ (a b : ℕ) (ctx : Fin k → Fin S) (f : (Fin (a + b) → Fin S) → ℝ),
      ∑ x : Fin (a + b) → Fin S, vocabBlockWeightSeq P ctx (a + b) x * f x =
        ∑ y : Fin a → Fin S, vocabBlockWeightSeq P ctx a y *
          ∑ z : Fin b → Fin S,
            vocabBlockWeightSeq P (vocabShiftContextN ctx a y) b z * f (vocabAppendSeq y z)
  | 0, b, ctx, f => by
    rw [sum_vocabBlockWeightSeq_cast (Nat.zero_add b) P ctx,
      Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin S)
        (fun _ _ hy ↦ absurd (funext fun i ↦ Fin.elim0 i) hy)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [vocabBlockWeightSeq_zero, vocabShiftContextN_zero, one_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [show vocabAppendSeq (Fin.elim0 : Fin 0 → Fin S) z =
        fun i ↦ z (Fin.cast (Nat.zero_add b) i) from funext fun i ↦ by
      rw [vocabAppendSeq_apply, dite_eq_right (by omega)]; exact congrArg z (Fin.ext rfl)]
  | a + 1, b, ctx, f => by
    rw [sum_vocabBlockWeightSeq_cast (Nat.succ_add a b) P ctx,
      sum_vocabBlockWeightSeq_cons P ctx (a + b),
      ← Equiv.sum_comp (vocabConsEquiv S a).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun sym _ ↦ ?_
    change _ = ∑ y' : Fin a → Fin S, (vocabSimplexWeight S (P ctx) sym *
      vocabBlockWeightSeq P (vocabShiftContext ctx sym) a y') * _
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    rw [sum_vocabBlockWeightSeq_add P a b (vocabShiftContext ctx sym)]
    refine Finset.sum_congr rfl fun y' _ ↦ congrArg _ (Finset.sum_congr rfl fun z _ ↦ ?_)
    have happ : (fun i ↦ vocabConsSeq sym (vocabAppendSeq y' z) (Fin.cast (Nat.succ_add a b) i)) =
        vocabAppendSeq ((vocabConsEquiv S a).symm (sym, y')) z := by
      funext i
      change vocabConsSeq sym (vocabAppendSeq y' z) (Fin.cast _ i) =
        vocabAppendSeq (vocabConsSeq sym y') z i
      simp only [vocabConsSeq, vocabAppendSeq_apply, Fin.val_cast]
      split_ifs <;> first | rfl | exact congrArg z (Fin.ext (by dsimp; omega)) | omega
    rw [happ, vocabShiftContextN_cons]; rfl

private lemma sum_vocabBlockWeightSeq_split {S k r L : ℕ}
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (ctx : Fin k → Fin S)
    (f : (Fin ((r + 1) * L) → Fin S) → ℝ) :
    ∑ z, vocabBlockWeightSeq P ctx ((r + 1) * L) z * f z =
      ∑ y : Fin (r * L) → Fin S, vocabBlockWeightSeq P ctx (r * L) y *
        ∑ z₂ : Fin L → Fin S, vocabBlockWeightSeq P (vocabShiftContextN ctx (r * L) y) L z₂ *
          f (fun i ↦ vocabAppendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) := by
  rw [sum_vocabBlockWeightSeq_cast (Nat.succ_mul r L) P ctx, sum_vocabBlockWeightSeq_add]

private lemma sum_vocabBlockWeightSeq_mul_le {S k r L : ℕ}
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (ctx : Fin k → Fin S)
    (f : (Fin ((r + 1) * L) → Fin S) → ℝ) (g : (Fin (r * L) → Fin S) → ℝ)
    (h : (Fin k → Fin S) → (Fin L → Fin S) → ℝ) {b c : ℝ}
    (hsplit : ∀ y z₂, f (fun i ↦ vocabAppendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) =
      g y * h (vocabShiftContextN ctx (r * L) y) z₂)
    (hg0 : ∀ y, 0 ≤ g y) (hg_le : ∑ y, vocabBlockWeightSeq P ctx (r * L) y * g y ≤ b)
    (hh_le : ∀ ctx', ∑ z₂, vocabBlockWeightSeq P ctx' L z₂ * h ctx' z₂ ≤ c) (hc0 : 0 ≤ c) :
    ∑ z, vocabBlockWeightSeq P ctx ((r + 1) * L) z * f z ≤ b * c := by
  rw [sum_vocabBlockWeightSeq_split]
  have h1 : ∀ y, ∑ z₂, vocabBlockWeightSeq P (vocabShiftContextN ctx (r * L) y) L z₂ *
        f (fun i ↦ vocabAppendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) ≤ g y * c := fun y ↦ by
    simp_rw [hsplit y, show ∀ z₂, vocabBlockWeightSeq P (vocabShiftContextN ctx (r * L) y) L z₂ *
        (g y * h (vocabShiftContextN ctx (r * L) y) z₂) =
      g y * (vocabBlockWeightSeq P (vocabShiftContextN ctx (r * L) y) L z₂ *
        h (vocabShiftContextN ctx (r * L) y) z₂) from fun _ ↦ by ring, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hh_le _) (hg0 y)
  calc _ ≤ ∑ y, vocabBlockWeightSeq P ctx (r * L) y * (g y * c) := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (h1 y) (vocabBlockWeightSeq_nonneg P _ ctx y)
    _ = (∑ y, vocabBlockWeightSeq P ctx (r * L) y * g y) * c := by
      simp_rw [← mul_assoc, ← Finset.sum_mul]
    _ ≤ b * c := mul_le_mul_of_nonneg_right hg_le hc0

private lemma sum_vocabBlockWeightSeq_mul_ge {S k r L : ℕ}
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (ctx : Fin k → Fin S)
    (f : (Fin ((r + 1) * L) → Fin S) → ℝ) (g : (Fin (r * L) → Fin S) → ℝ)
    (h : (Fin k → Fin S) → (Fin L → Fin S) → ℝ) {b c : ℝ}
    (hsplit : ∀ y z₂, f (fun i ↦ vocabAppendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) =
      g y * h (vocabShiftContextN ctx (r * L) y) z₂)
    (hg0 : ∀ y, 0 ≤ g y) (hg_ge : b ≤ ∑ y, vocabBlockWeightSeq P ctx (r * L) y * g y)
    (hh_ge : ∀ ctx', c ≤ ∑ z₂, vocabBlockWeightSeq P ctx' L z₂ * h ctx' z₂) (hc0 : 0 ≤ c) :
    b * c ≤ ∑ z, vocabBlockWeightSeq P ctx ((r + 1) * L) z * f z := by
  rw [sum_vocabBlockWeightSeq_split]
  have h1 : ∀ y, g y * c ≤ ∑ z₂, vocabBlockWeightSeq P (vocabShiftContextN ctx (r * L) y) L z₂ *
      f (fun i ↦ vocabAppendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) := fun y ↦ by
    simp_rw [hsplit y, show ∀ z₂, vocabBlockWeightSeq P (vocabShiftContextN ctx (r * L) y) L z₂ *
        (g y * h (vocabShiftContextN ctx (r * L) y) z₂) =
      g y * (vocabBlockWeightSeq P (vocabShiftContextN ctx (r * L) y) L z₂ *
        h (vocabShiftContextN ctx (r * L) y) z₂) from fun _ ↦ by ring, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hh_ge _) (hg0 y)
  calc b * c ≤ (∑ y, vocabBlockWeightSeq P ctx (r * L) y * g y) * c :=
          mul_le_mul_of_nonneg_right hg_ge hc0
    _ = ∑ y, vocabBlockWeightSeq P ctx (r * L) y * (g y * c) := by
      simp_rw [Finset.sum_mul, mul_assoc]
    _ ≤ _ := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (h1 y) (vocabBlockWeightSeq_nonneg P _ ctx y)

private lemma sum_vocabBlockWeightSeq_add_le {S k r L : ℕ} (hS : 0 < S)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (ctx : Fin k → Fin S)
    (f : (Fin ((r + 1) * L) → Fin S) → ℝ) (g : (Fin (r * L) → Fin S) → ℝ)
    (h : (Fin k → Fin S) → (Fin L → Fin S) → ℝ) {b c : ℝ}
    (hsplit : ∀ y z₂, f (fun i ↦ vocabAppendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) ≤
      g y + h (vocabShiftContextN ctx (r * L) y) z₂)
    (hg_le : ∑ y, vocabBlockWeightSeq P ctx (r * L) y * g y ≤ b)
    (hh_le : ∀ ctx', ∑ z₂, vocabBlockWeightSeq P ctx' L z₂ * h ctx' z₂ ≤ c) :
    ∑ z, vocabBlockWeightSeq P ctx ((r + 1) * L) z * f z ≤ b + c := by
  rw [sum_vocabBlockWeightSeq_split]
  have houter : ∀ y, ∑ z₂, vocabBlockWeightSeq P (vocabShiftContextN ctx (r * L) y) L z₂ *
        f (fun i ↦ vocabAppendSeq y z₂ (Fin.cast (Nat.succ_mul r L) i)) ≤ g y + c := fun y ↦ by
    calc _ ≤ ∑ z₂, vocabBlockWeightSeq P (vocabShiftContextN ctx (r * L) y) L z₂ *
            (g y + h (vocabShiftContextN ctx (r * L) y) z₂) := Finset.sum_le_sum fun z₂ _ ↦
              mul_le_mul_of_nonneg_left (hsplit y z₂) (vocabBlockWeightSeq_nonneg P _ _ z₂)
      _ = g y + ∑ z₂, vocabBlockWeightSeq P (vocabShiftContextN ctx (r * L) y) L z₂ *
            h (vocabShiftContextN ctx (r * L) y) z₂ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            sum_vocabBlockWeightSeq hS, one_mul]
      _ ≤ g y + c := by linarith [hh_le (vocabShiftContextN ctx (r * L) y)]
  calc _ ≤ ∑ y, vocabBlockWeightSeq P ctx (r * L) y * (g y + c) := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (houter y) (vocabBlockWeightSeq_nonneg P _ ctx y)
    _ = (∑ y, vocabBlockWeightSeq P ctx (r * L) y * g y) + c := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_vocabBlockWeightSeq hS, one_mul]
    _ ≤ b + c := by linarith

private lemma sum_vocabOrderKSeqWeight_cast' {S k a b : ℕ} (hab : a = b)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (f : (Fin a → Fin S) → ℝ) :
    ∑ x : Fin a → Fin S, vocabOrderKSeqWeight S k ν P a x * f x =
      ∑ x : Fin b → Fin S, vocabOrderKSeqWeight S k ν P b x * f (fun i ↦ x ⟨i.1, by omega⟩) := by
  subst hab; rfl

private lemma sum_vocabOrderKSeqWeight_append {S k t₀ : ℕ} (hkt₀ : k ≤ t₀)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (n : ℕ) (f : (Fin (t₀ + n) → Fin S) → ℝ) :
    ∑ x : Fin (t₀ + n) → Fin S, vocabOrderKSeqWeight S k ν P (t₀ + n) x * f x =
      ∑ y : Fin t₀ → Fin S, vocabOrderKSeqWeight S k ν P t₀ y *
        ∑ z : Fin n → Fin S,
          vocabBlockWeightSeq P (vocabLastContext S k t₀ hkt₀ y) n z * f (vocabAppendSeq y z) := by
  let e : (Fin (t₀ + n) → Fin S) ≃ (Fin t₀ → Fin S) × (Fin n → Fin S) :=
    ⟨fun x ↦ (vocabPrefixOf t₀ n x, vocabSuffixOf t₀ n x), fun p ↦ vocabAppendSeq p.1 p.2,
      vocabAppendSeq_prefix_suffix t₀ n,
      fun p ↦ Prod.ext (vocabPrefixOf_appendSeq _ _) (vocabSuffixOf_appendSeq _ _)⟩
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change vocabOrderKSeqWeight S k ν P (t₀ + n) (vocabAppendSeq y z) * f (vocabAppendSeq y z) = _
  rw [vocabOrderKSeqWeight_append_block hkt₀ ν P y n z, mul_assoc]

private lemma vocabOrderKSeqPMF_toMeasure_apply' {S : ℕ} (hS : 0 < S) (k : ℕ)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) (t : ℕ)
    (s : Set (Fin t → Fin S)) :
    (vocabOrderKSeqPMF S k hS ν P t).toMeasure s =
      ENNReal.ofReal (∑ y : Fin t → Fin S, s.indicator (vocabOrderKSeqWeight S k ν P t) y) := by
  classical
  rw [PMF.toMeasure_apply_fintype]
  have hsum : ∑ y : Fin t → Fin S, s.indicator (vocabOrderKSeqPMF S k hS ν P t) y =
      ∑ y : Fin t → Fin S, ENNReal.ofReal (s.indicator (vocabOrderKSeqWeight S k ν P t) y) :=
    Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ s <;> simp [hy, vocabOrderKSeqPMF_apply]
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦
    Set.indicator_nonneg (fun _ _ ↦ vocabOrderKSeqWeight_nonneg _ _ _ _ _ _) y)]

/-- Prefix marginalization of `vocabOrderKSeqPMF` from length `b` down to length `a ≥ k`. -/
lemma vocabOrderKSeqPMF_prefix_eq {S k a b : ℕ} (hS : 0 < S) (hka : k ≤ a) (hab : a ≤ b)
    (ν : PMF (Fin k → Fin S)) (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (s : Set (Fin a → Fin S)) :
    (vocabOrderKSeqPMF S k hS ν P b).toMeasure
        {x : Fin b → Fin S | (fun i : Fin a ↦ x ⟨i.1, lt_of_lt_of_le i.2 hab⟩) ∈ s} =
      (vocabOrderKSeqPMF S k hS ν P a).toMeasure s := by
  classical
  rw [vocabOrderKSeqPMF_toMeasure_apply', vocabOrderKSeqPMF_toMeasure_apply']; congr 1
  simp_rw [Set.indicator_apply, show ∀ (n : ℕ) (u : Set (Fin n → Fin S)) (x : Fin n → Fin S),
      (if x ∈ u then vocabOrderKSeqWeight S k ν P n x else 0) =
        vocabOrderKSeqWeight S k ν P n x * (if x ∈ u then (1 : ℝ) else 0) from
    fun _ _ _ ↦ by split_ifs <;> ring]
  rw [sum_vocabOrderKSeqWeight_cast' (Nat.add_sub_of_le hab).symm ν P]
  simpa using sum_vocabOrderKSeqWeight_append_prefix hS hka ν P
    (fun y ↦ if y ∈ s then (1 : ℝ) else 0) (b - a)

/-- Subblock concentration bound lifting a uniform conditional block bound to
`vocabOrderKSeqPMF`. -/
lemma vocabOrderKSeqPMF_subblock_le {S k a L t_end : ℕ} (hS : 0 < S) (hka : k ≤ a)
    (hat : a + L ≤ t_end) (ν : PMF (Fin k → Fin S))
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (E : (Fin k → Fin S) → (Fin L → Fin S) → Bool) {B_val : ℝ}
    (hbound : ∀ ctx : Fin k → Fin S,
      ∑ z : Fin L → Fin S,
        vocabBlockWeightSeq P ctx L z * (if E ctx z = true then (1 : ℝ) else 0) ≤ B_val) :
    (vocabOrderKSeqPMF S k hS ν P t_end).toMeasure
        {x : Fin t_end → Fin S |
          E (vocabLastContext S k a hka (fun i : Fin a ↦ x ⟨i.1, by omega⟩))
            (fun r : Fin L ↦ x ⟨a + r.1, by omega⟩) = true} ≤
      ENNReal.ofReal B_val := by
  classical
  rw [vocabOrderKSeqPMF_toMeasure_apply']; refine ENNReal.ofReal_le_ofReal ?_
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq,
    show ∀ x : Fin t_end → Fin S,
        (if E (vocabLastContext S k a hka (fun i : Fin a ↦ x ⟨i.1, by omega⟩))
            (fun r : Fin L ↦ x ⟨a + r.1, by omega⟩) = true
          then vocabOrderKSeqWeight S k ν P t_end x else 0) =
        vocabOrderKSeqWeight S k ν P t_end x *
          (if E (vocabLastContext S k a hka (fun i : Fin a ↦ x ⟨i.1, by omega⟩))
              (fun r : Fin L ↦ x ⟨a + r.1, by omega⟩) = true
            then (1 : ℝ) else 0) from fun _ ↦ by split_ifs <;> ring]
  rw [sum_vocabOrderKSeqWeight_cast' (Nat.add_sub_of_le hat).symm ν P]
  have hpre : ∑ x : Fin ((a + L) + (t_end - (a + L))) → Fin S,
      vocabOrderKSeqWeight S k ν P ((a + L) + (t_end - (a + L))) x *
        (if E (vocabLastContext S k a hka (fun i : Fin a ↦ x ⟨i.1, by omega⟩))
            (fun r : Fin L ↦ x ⟨a + r.1, by omega⟩) = true
          then (1 : ℝ) else 0) =
      ∑ y' : Fin (a + L) → Fin S, vocabOrderKSeqWeight S k ν P (a + L) y' *
        (if E (vocabLastContext S k a hka (vocabPrefixOf a L y')) (vocabSuffixOf a L y') = true
          then (1 : ℝ) else 0) :=
    sum_vocabOrderKSeqWeight_append_prefix hS (by omega : k ≤ a + L) ν P
      (fun y' : Fin (a + L) → Fin S ↦
        if E (vocabLastContext S k a hka (vocabPrefixOf a L y')) (vocabSuffixOf a L y') = true
          then (1 : ℝ) else 0)
      (t_end - (a + L))
  rw [hpre, sum_vocabOrderKSeqWeight_append hka ν P L]
  simp_rw [vocabPrefixOf_appendSeq, vocabSuffixOf_appendSeq]
  calc ∑ y : Fin a → Fin S, vocabOrderKSeqWeight S k ν P a y *
          ∑ z : Fin L → Fin S, vocabBlockWeightSeq P (vocabLastContext S k a hka y) L z *
            (if E (vocabLastContext S k a hka y) z = true then (1 : ℝ) else 0)
      ≤ ∑ y : Fin a → Fin S, vocabOrderKSeqWeight S k ν P a y * B_val := Finset.sum_le_sum fun _ _ ↦
          mul_le_mul_of_nonneg_left (hbound _) (vocabOrderKSeqWeight_nonneg _ _ _ _ _ _)
    _ = B_val := by rw [← Finset.sum_mul, sum_vocabOrderKSeqWeight S k hS ν P a, one_mul]

/-! ### First-visit probe probability bounds and trial streak bounds -/

private lemma sum_vocabRunProbe_saw1 {S k : ℕ} (hS : 0 < S)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (hP0 : ∀ v i, 0 ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1)
    (u : Fin k → Fin S) (j : Fin S) :
    ∀ (n : ℕ) (ctx : Fin k → Fin S),
      ∑ z : Fin n → Fin S, vocabBlockWeightSeq P ctx n z *
          (if (runVocabProbe u j (ctx, .waiting) n z).2 = .saw1 then (1 : ℝ) else 0) =
        P u j * ∑ z : Fin n → Fin S, vocabBlockWeightSeq P ctx n z *
          (if (runVocabProbe u j (ctx, .waiting) n z).2 ≠ .waiting then (1 : ℝ) else 0)
  | 0, _ => by simp [runVocabProbe_zero]
  | n + 1, ctx => by
    rw [sum_vocabBlockWeightSeq_cons, sum_vocabBlockWeightSeq_cons]
    have hstep : ∀ sym (z' : Fin n → Fin S),
        runVocabProbe u j (ctx, .waiting) (n + 1) (vocabConsSeq sym z') =
          runVocabProbe u j (vocabProbeStep u j (ctx, .waiting) sym) n z' := fun _ _ ↦ by
      rw [runVocabProbe_succ]; rfl
    simp_rw [hstep]
    by_cases hcu : ctx = u
    · subst hcu
      have hsw : ∀ sym : Fin S, vocabSimplexWeight S (P ctx) sym = P ctx sym :=
        fun sym ↦ vocabSimplexWeight_eq_of_mem_simplex (hP0 ctx) (hP1 ctx) sym
      have hlhs : ∀ sym : Fin S,
          vocabSimplexWeight S (P ctx) sym * ∑ z' : Fin n → Fin S,
            vocabBlockWeightSeq P (vocabShiftContext ctx sym) n z' *
              (if (runVocabProbe ctx j (vocabProbeStep ctx j (ctx, .waiting) sym) n z').2 = .saw1
                then (1 : ℝ) else 0) = if sym = j then P ctx j else 0 := fun sym ↦ by
        by_cases hsj : sym = j
        · subst hsj
          have hp : vocabProbeStep ctx sym (ctx, .waiting) sym =
              (vocabShiftContext ctx sym, .saw1) := by simp [vocabProbeStep_def]
          simp only [hp, runVocabProbe_saw1, ↓reduceIte, mul_one, sum_vocabBlockWeightSeq hS, hsw]
        · have hp : vocabProbeStep ctx j (ctx, .waiting) sym =
              (vocabShiftContext ctx sym, .saw0) := by simp [vocabProbeStep_def, hsj]
          simp only [hp, runVocabProbe_saw0, show (VocabProbeState.saw0 = .saw1) ↔ False by simp,
            ↓reduceIte, mul_zero, Finset.sum_const_zero, hsj]
      have hrhs : ∀ sym : Fin S,
          vocabSimplexWeight S (P ctx) sym * ∑ z' : Fin n → Fin S,
            vocabBlockWeightSeq P (vocabShiftContext ctx sym) n z' *
              (if (runVocabProbe ctx j (vocabProbeStep ctx j (ctx, .waiting) sym) n z').2 ≠ .waiting
                then (1 : ℝ) else 0) = P ctx sym := fun sym ↦ by
        by_cases hsj : sym = j
        · subst hsj
          have hp : vocabProbeStep ctx sym (ctx, .waiting) sym =
              (vocabShiftContext ctx sym, .saw1) := by simp [vocabProbeStep_def]
          simp only [hp, runVocabProbe_saw1, ne_eq,
            show ¬ (VocabProbeState.saw1 = .waiting) by simp, not_false_eq_true, ↓reduceIte,
            mul_one, sum_vocabBlockWeightSeq hS, hsw]
        · have hp : vocabProbeStep ctx j (ctx, .waiting) sym =
              (vocabShiftContext ctx sym, .saw0) := by simp [vocabProbeStep_def, hsj]
          simp only [hp, runVocabProbe_saw0, ne_eq,
            show ¬ (VocabProbeState.saw0 = .waiting) by simp, not_false_eq_true, ↓reduceIte,
            mul_one, sum_vocabBlockWeightSeq hS, hsw]
      simp only [hlhs, hrhs, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hP1 ctx, mul_one]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun sym _ ↦ ?_
      have hp : vocabProbeStep u j (ctx, .waiting) sym = (vocabShiftContext ctx sym, .waiting) := by
        simp [vocabProbeStep_def, hcu]
      simp_rw [hp, sum_vocabRunProbe_saw1 hS P hP0 hP1 u j n (vocabShiftContext ctx sym)]; ring

private lemma sum_vocabRunProbe_saw1_le {S k : ℕ} (hS : 0 < S)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (hP0 : ∀ v i, 0 ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1)
    (u : Fin k → Fin S) (j : Fin S) (n : ℕ) (ctx : Fin k → Fin S) :
    ∑ z : Fin n → Fin S, vocabBlockWeightSeq P ctx n z *
        (if (runVocabProbe u j (ctx, .waiting) n z).2 = .saw1 then (1 : ℝ) else 0) ≤ P u j := by
  rw [sum_vocabRunProbe_saw1 hS P hP0 hP1 u j n ctx]
  have hle : ∑ z : Fin n → Fin S, vocabBlockWeightSeq P ctx n z *
      (if (runVocabProbe u j (ctx, .waiting) n z).2 ≠ .waiting then (1 : ℝ) else 0) ≤ 1 := by
    calc _ ≤ ∑ z : Fin n → Fin S, vocabBlockWeightSeq P ctx n z := Finset.sum_le_sum fun z _ ↦ by
          split_ifs
          · exact le_of_eq (mul_one _)
          · rw [mul_zero]; exact vocabBlockWeightSeq_nonneg P n ctx z
      _ = 1 := sum_vocabBlockWeightSeq hS P n ctx
  exact (mul_le_mul_of_nonneg_left hle (hP0 u j)).trans_eq (mul_one _)

private lemma vocabBlockWeightSeq_ge_pow {S k : ℕ}
    {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)} {c : ℝ} (hc0 : 0 ≤ c)
    (hPc : ∀ v i, c ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1) :
    ∀ (n : ℕ) (ctx : Fin k → Fin S) (z : Fin n → Fin S), c ^ n ≤ vocabBlockWeightSeq P ctx n z
  | 0, _, _ => by simp
  | n + 1, ctx, z => by
    have hbw : c ≤ vocabSimplexWeight S (P ctx) (z 0) := by
      rw [vocabSimplexWeight_eq_of_mem_simplex (fun i ↦ hc0.trans (hPc ctx i)) (hP1 ctx)]
      exact hPc ctx (z 0)
    rw [vocabBlockWeightSeq_succ, pow_succ']
    exact mul_le_mul hbw (vocabBlockWeightSeq_ge_pow hc0 hPc hP1 n _ _) (pow_nonneg hc0 n)
      (vocabSimplexWeight_nonneg _ _ _)

private lemma c_le_one_of_bounds {S k : ℕ} (hS : 0 < S)
    {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)} {c : ℝ} (hc0 : 0 ≤ c)
    (hPc : ∀ v i, c ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1) : c ≤ 1 := by
  let u₀ : Fin k → Fin S := fun _ ↦ ⟨0, hS⟩; let i₀ : Fin S := ⟨0, hS⟩
  have hi_le : P u₀ i₀ ≤ ∑ i : Fin S, P u₀ i :=
    Finset.single_le_sum (fun i _ ↦ hc0.trans (hPc u₀ i)) (Finset.mem_univ i₀)
  linarith [hPc u₀ i₀, hP1 u₀]

private lemma sum_vocabRunProbe_waiting_step_le {S k : ℕ} (hS : 0 < S)
    {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)} {c : ℝ} (hc0 : 0 ≤ c)
    (hPc : ∀ v i, c ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1)
    (u : Fin k → Fin S) (j : Fin S) (ctx : Fin k → Fin S) :
    ∑ z : Fin (k + 1) → Fin S, vocabBlockWeightSeq P ctx (k + 1) z *
        (if (runVocabProbe u j (ctx, .waiting) (k + 1) z).2 = .waiting then (1 : ℝ) else 0) ≤
      1 - c ^ (k + 1) := by
  let zStar : Fin (k + 1) → Fin S := vocabAppendSeq u (fun _ : Fin 1 ↦ j)
  have hz_not : (runVocabProbe u j (ctx, .waiting) (k + 1) zStar).2 ≠ .waiting := by
    dsimp [zStar]; rw [runVocabProbe_add]
    have h1 : (runVocabProbe u j (ctx, .waiting) k u).1 = u := by
      rw [runVocabProbe_fst, vocabShiftContextN_self]
    let st1 := runVocabProbe u j (ctx, .waiting) k u
    rw [runVocabProbe_one, vocabProbeStep_def]; cases hph : st1.2 <;> simp [h1]
  have hwt : c ^ (k + 1) ≤ vocabBlockWeightSeq P ctx (k + 1) zStar :=
    vocabBlockWeightSeq_ge_pow hc0 hPc hP1 (k + 1) ctx zStar
  calc _ ≤ ∑ z : Fin (k + 1) → Fin S, (vocabBlockWeightSeq P ctx (k + 1) z -
          if z = zStar then vocabBlockWeightSeq P ctx (k + 1) zStar else 0) :=
        Finset.sum_le_sum fun z _ ↦ by
          by_cases hz : z = zStar
          · subst hz; simp only [hz_not, ↓reduceIte, mul_zero, sub_self, le_refl]
          · simp only [hz, ↓reduceIte, sub_zero]; split_ifs
            · exact le_of_eq (mul_one _)
            · rw [mul_zero]; exact vocabBlockWeightSeq_nonneg P _ ctx z
    _ = 1 - vocabBlockWeightSeq P ctx (k + 1) zStar := by
        rw [Finset.sum_sub_distrib, sum_vocabBlockWeightSeq hS, Finset.sum_ite_eq']; simp
    _ ≤ 1 - c ^ (k + 1) := by linarith

private lemma sum_vocabRunProbe_waiting_le {S k : ℕ} (hS : 0 < S)
    {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)} {c : ℝ} (hc0 : 0 ≤ c)
    (hPc : ∀ v i, c ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1)
    (u : Fin k → Fin S) (j : Fin S) :
    ∀ (M : ℕ) (ctx : Fin k → Fin S),
      ∑ z : Fin (M * (k + 1)) → Fin S, vocabBlockWeightSeq P ctx (M * (k + 1)) z *
          (if (runVocabProbe u j (ctx, .waiting) (M * (k + 1)) z).2 = .waiting then (1 : ℝ) else 0)
        ≤ (1 - c ^ (k + 1)) ^ M
  | 0, ctx => by
    simp only [pow_zero]
    calc _ ≤ ∑ z : Fin (0 * (k + 1)) → Fin S, vocabBlockWeightSeq P ctx (0 * (k + 1)) z :=
          Finset.sum_le_sum fun z _ ↦ by
            split_ifs
            · exact le_of_eq (mul_one _)
            · rw [mul_zero]; exact vocabBlockWeightSeq_nonneg P _ ctx z
      _ = 1 := sum_vocabBlockWeightSeq hS P _ ctx
  | M + 1, ctx => by
    have hc_le1 : c ^ (k + 1) ≤ 1 := pow_le_one₀ hc0 (c_le_one_of_bounds hS hc0 hPc hP1)
    rw [pow_succ]
    refine sum_vocabBlockWeightSeq_mul_le P ctx _ _ _ (fun y z₂ ↦ ?_)
      (fun _ ↦ by split_ifs <;> norm_num) (sum_vocabRunProbe_waiting_le hS hc0 hPc hP1 u j M ctx)
      (fun ctx' ↦ sum_vocabRunProbe_waiting_step_le hS hc0 hPc hP1 u j ctx') (by linarith)
    rw [runVocabProbe_cast (Nat.succ_mul M (k + 1)) u j (ctx, .waiting) (vocabAppendSeq y z₂),
      runVocabProbe_add]
    have hfst := runVocabProbe_fst u j (M * (k + 1)) (ctx, .waiting) y
    cases hph : (runVocabProbe u j (ctx, .waiting) (M * (k + 1)) y).2
    · rw [show runVocabProbe u j (ctx, .waiting) (M * (k + 1)) y =
        (vocabShiftContextN ctx (M * (k + 1)) y, .waiting) from Prod.ext hfst hph]; simp
    · rw [show runVocabProbe u j (ctx, .waiting) (M * (k + 1)) y =
        (vocabShiftContextN ctx (M * (k + 1)) y, .saw1) from Prod.ext hfst hph,
        runVocabProbe_saw1]; norm_num
    · rw [show runVocabProbe u j (ctx, .waiting) (M * (k + 1)) y =
        (vocabShiftContextN ctx (M * (k + 1)) y, .saw0) from Prod.ext hfst hph,
        runVocabProbe_saw0]; norm_num

private lemma sum_vocabRunProbe_saw1_ge {S k : ℕ} (hS : 0 < S)
    {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)} {c : ℝ} (hc0 : 0 ≤ c)
    (hPc : ∀ v i, c ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1)
    (u : Fin k → Fin S) (j : Fin S) (M : ℕ) (ctx : Fin k → Fin S) :
    P u j * (1 - (1 - c ^ (k + 1)) ^ M) ≤
      ∑ z : Fin (M * (k + 1)) → Fin S, vocabBlockWeightSeq P ctx (M * (k + 1)) z *
        (if (runVocabProbe u j (ctx, .waiting) (M * (k + 1)) z).2 = .saw1 then (1 : ℝ) else 0) := by
  have hP0 : ∀ v i, 0 ≤ P v i := fun v i ↦ hc0.trans (hPc v i)
  rw [sum_vocabRunProbe_saw1 hS P hP0 hP1 u j (M * (k + 1)) ctx]
  have hrew : ∀ z : Fin (M * (k + 1)) → Fin S,
      vocabBlockWeightSeq P ctx (M * (k + 1)) z *
          (if (runVocabProbe u j (ctx, .waiting) (M * (k + 1)) z).2 ≠ .waiting
            then (1 : ℝ) else 0) =
        vocabBlockWeightSeq P ctx (M * (k + 1)) z - vocabBlockWeightSeq P ctx (M * (k + 1)) z *
          (if (runVocabProbe u j (ctx, .waiting) (M * (k + 1)) z).2 = .waiting
            then (1 : ℝ) else 0) := fun z ↦ by
    by_cases h : (runVocabProbe u j (ctx, .waiting) (M * (k + 1)) z).2 = .waiting <;> simp [h]
  simp_rw [hrew, Finset.sum_sub_distrib, sum_vocabBlockWeightSeq hS]
  exact mul_le_mul_of_nonneg_left
    (by linarith [sum_vocabRunProbe_waiting_le hS hc0 hPc hP1 u j M ctx]) (hP0 u j)

/-- Conditional hitting probability bounds for a length-`M * (k + 1)` first-visit probe block
for target transition `(u, j)` starting from any context `ctx`. -/
lemma vocabSubblock_prob_bounds {S k : ℕ} (hS : 0 < S)
    {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)} {c : ℝ} (hc0 : 0 ≤ c)
    (hPc : ∀ v i, c ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1)
    (u : Fin k → Fin S) (j : Fin S) (M : ℕ) (ctx : Fin k → Fin S) :
    P u j * (1 - (1 - c ^ (k + 1)) ^ M) ≤
        ∑ z : Fin (M * (k + 1)) → Fin S,
          vocabBlockWeightSeq P ctx (M * (k + 1)) z *
            (if vocabProbePasses u j (M * (k + 1)) ctx z = true then (1 : ℝ) else 0) ∧
      ∑ z : Fin (M * (k + 1)) → Fin S,
          vocabBlockWeightSeq P ctx (M * (k + 1)) z *
            (if vocabProbePasses u j (M * (k + 1)) ctx z = true then (1 : ℝ) else 0) ≤
        P u j := by
  have hP0 : ∀ v i, 0 ≤ P v i := fun v i ↦ hc0.trans (hPc v i)
  simp_rw [show ∀ z : Fin (M * (k + 1)) → Fin S,
      (if vocabProbePasses u j (M * (k + 1)) ctx z = true then (1 : ℝ) else 0) =
        (if (runVocabProbe u j (ctx, .waiting) (M * (k + 1)) z).2 = .saw1
          then (1 : ℝ) else 0) from
    fun z ↦ by simp only [vocabProbePasses_def, decide_eq_true_eq]]
  exact ⟨sum_vocabRunProbe_saw1_ge hS hc0 hPc hP1 u j M ctx,
    sum_vocabRunProbe_saw1_le hS P hP0 hP1 u j (M * (k + 1)) ctx⟩

private lemma sum_vocabTrialAllSaw1_le {S k : ℕ} (hS : 0 < S)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (hP0 : ∀ v i, 0 ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1)
    (u : Fin k → Fin S) (j : Fin S) (wLen : ℕ) :
    ∀ (r : ℕ) (ctx : Fin k → Fin S),
      ∑ z : Fin (r * wLen) → Fin S, vocabBlockWeightSeq P ctx (r * wLen) z *
          (if vocabTrialAllSaw1 u j wLen ctx r z = true then (1 : ℝ) else 0) ≤ (P u j) ^ r
  | 0, _ => by simp [sum_vocabBlockWeightSeq hS]
  | r + 1, ctx => by
    rw [pow_succ]
    refine sum_vocabBlockWeightSeq_mul_le P ctx _ _
      (fun ctx' z₂ ↦ if vocabProbePasses u j wLen ctx' z₂ = true then (1 : ℝ) else 0)
      (fun y z₂ ↦ ?_) (fun _ ↦ by split_ifs <;> norm_num)
      (sum_vocabTrialAllSaw1_le hS P hP0 hP1 u j wLen r ctx)
      (fun ctx' ↦ by
        simp only [vocabProbePasses_def, decide_eq_true_eq]
        exact sum_vocabRunProbe_saw1_le hS P hP0 hP1 u j wLen ctx') (hP0 u j)
    rw [vocabTrialAllSaw1_appendSeq]
    cases vocabTrialAllSaw1 u j wLen ctx r y <;>
      cases vocabProbePasses u j wLen (vocabShiftContextN ctx (r * wLen) y) z₂ <;> simp

private lemma sum_vocabTrialAllSaw1_ge {S k : ℕ} (hS : 0 < S)
    {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)} {c : ℝ} (hc0 : 0 ≤ c)
    (hPc : ∀ v i, c ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1)
    (u : Fin k → Fin S) (j : Fin S) (M : ℕ) :
    ∀ (r : ℕ) (ctx : Fin k → Fin S),
      (P u j * (1 - (1 - c ^ (k + 1)) ^ M)) ^ r ≤
        ∑ z : Fin (r * (M * (k + 1))) → Fin S, vocabBlockWeightSeq P ctx (r * (M * (k + 1))) z *
          (if vocabTrialAllSaw1 u j (M * (k + 1)) ctx r z = true then (1 : ℝ) else 0)
  | 0, _ => by simp [sum_vocabBlockWeightSeq hS]
  | r + 1, ctx => by
    have hc_le1 : c ^ (k + 1) ≤ 1 := pow_le_one₀ hc0 (c_le_one_of_bounds hS hc0 hPc hP1)
    have hq_le1 : (1 - c ^ (k + 1)) ^ M ≤ 1 :=
      pow_le_one₀ (by linarith) (sub_le_self _ (pow_nonneg hc0 _))
    rw [pow_succ]
    refine sum_vocabBlockWeightSeq_mul_ge P ctx _ _ _ (fun y z₂ ↦ ?_)
      (fun _ ↦ by split_ifs <;> norm_num) (sum_vocabTrialAllSaw1_ge hS hc0 hPc hP1 u j M r ctx)
      (fun ctx' ↦ (vocabSubblock_prob_bounds hS hc0 hPc hP1 u j M ctx').1)
      (mul_nonneg (hc0.trans (hPc u j)) (by linarith))
    rw [vocabTrialAllSaw1_appendSeq]
    cases vocabTrialAllSaw1 u j (M * (k + 1)) ctx r y <;>
      cases vocabProbePasses u j (M * (k + 1))
        (vocabShiftContextN ctx (r * (M * (k + 1))) y) z₂ <;> simp

private lemma sum_anyVocabTrialPasses_le {S k : ℕ} (hS : 0 < S)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (hP0 : ∀ v i, 0 ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1)
    (u : Fin k → Fin S) (j : Fin S) (m wLen : ℕ) :
    ∀ (N : ℕ) (ctx : Fin k → Fin S),
      ∑ z : Fin (N * (m * wLen)) → Fin S, vocabBlockWeightSeq P ctx (N * (m * wLen)) z *
          (if anyVocabTrialPasses u j m wLen ctx N z = true then (1 : ℝ) else 0) ≤
        (N : ℝ) * (P u j) ^ m
  | 0, _ => by simp
  | N + 1, ctx => by
    refine (sum_vocabBlockWeightSeq_add_le hS P ctx
      (fun z ↦ if anyVocabTrialPasses u j m wLen ctx (N + 1) z = true then (1 : ℝ) else 0)
      (fun y : Fin (N * (m * wLen)) → Fin S ↦
        if anyVocabTrialPasses u j m wLen ctx N y = true then (1 : ℝ) else 0)
      (fun ctx' z₂ ↦ if vocabTrialAllSaw1 u j wLen ctx' m z₂ = true then (1 : ℝ) else 0)
      (fun y z₂ ↦ by
        rw [anyVocabTrialPasses_appendSeq]
        cases anyVocabTrialPasses u j m wLen ctx N y <;>
          cases vocabTrialAllSaw1 u j wLen (vocabShiftContextN ctx _ y) m z₂ <;> norm_num)
      (sum_anyVocabTrialPasses_le hS P hP0 hP1 u j m wLen N ctx)
      (fun ctx' ↦ sum_vocabTrialAllSaw1_le hS P hP0 hP1 u j wLen m ctx')).trans_eq
      (by push_cast; ring)

private lemma sum_not_anyVocabTrialPasses_le {S k : ℕ} (hS : 0 < S)
    {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)} {c : ℝ} (hc0 : 0 ≤ c)
    (hPc : ∀ v i, c ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1)
    (u : Fin k → Fin S) (j : Fin S) (m M : ℕ) :
    ∀ (N : ℕ) (ctx : Fin k → Fin S),
      ∑ z : Fin (N * (m * (M * (k + 1)))) → Fin S,
          vocabBlockWeightSeq P ctx (N * (m * (M * (k + 1)))) z *
            (if anyVocabTrialPasses u j m (M * (k + 1)) ctx N z = false
              then (1 : ℝ) else 0) ≤
        (1 - (P u j * (1 - (1 - c ^ (k + 1)) ^ M)) ^ m) ^ N
  | 0, _ => by simp [sum_vocabBlockWeightSeq hS]
  | N + 1, ctx => by
    have hc_le1 : c ^ (k + 1) ≤ 1 := pow_le_one₀ hc0 (c_le_one_of_bounds hS hc0 hPc hP1)
    have hq_nn : 0 ≤ (1 - c ^ (k + 1)) ^ M := pow_nonneg (by linarith) M
    have hq_le1 : (1 - c ^ (k + 1)) ^ M ≤ 1 :=
      pow_le_one₀ (by linarith) (sub_le_self _ (pow_nonneg hc0 _))
    have hPu_le1 : P u j ≤ 1 := by
      have hi_le : P u j ≤ ∑ i : Fin S, P u i :=
        Finset.single_le_sum (fun i _ ↦ hc0.trans (hPc u i)) (Finset.mem_univ j)
      linarith [hP1 u]
    have hbase_nn : 0 ≤ P u j * (1 - (1 - c ^ (k + 1)) ^ M) :=
      mul_nonneg (hc0.trans (hPc u j)) (by linarith)
    have hbase_le1 : P u j * (1 - (1 - c ^ (k + 1)) ^ M) ≤ 1 :=
      (mul_le_mul hPu_le1 (by linarith) (by linarith) zero_le_one).trans_eq (one_mul 1)
    rw [pow_succ]
    refine sum_vocabBlockWeightSeq_mul_le P ctx _ _
      (fun ctx' z₂ ↦ if vocabTrialAllSaw1 u j (M * (k + 1)) ctx' m z₂ = false then (1 : ℝ) else 0)
      (fun y z₂ ↦ by
        rw [anyVocabTrialPasses_appendSeq]
        cases anyVocabTrialPasses u j m (M * (k + 1)) ctx N y <;>
          cases vocabTrialAllSaw1 u j (M * (k + 1)) (vocabShiftContextN ctx _ y) m z₂ <;> norm_num)
      (fun _ ↦ by split_ifs <;> norm_num)
      (sum_not_anyVocabTrialPasses_le hS hc0 hPc hP1 u j m M N ctx)
      (fun ctx' ↦ by
        have hrew : ∀ z₂ : Fin (m * (M * (k + 1))) → Fin S,
            vocabBlockWeightSeq P ctx' (m * (M * (k + 1))) z₂ *
                (if vocabTrialAllSaw1 u j (M * (k + 1)) ctx' m z₂ = false
                  then (1 : ℝ) else 0) =
              vocabBlockWeightSeq P ctx' (m * (M * (k + 1))) z₂ -
                vocabBlockWeightSeq P ctx' (m * (M * (k + 1))) z₂ *
                  (if vocabTrialAllSaw1 u j (M * (k + 1)) ctx' m z₂ = true then (1 : ℝ) else 0) :=
          fun z₂ ↦ by cases vocabTrialAllSaw1 u j (M * (k + 1)) ctx' m z₂ <;> simp
        simp_rw [hrew, Finset.sum_sub_distrib, sum_vocabBlockWeightSeq hS]
        linarith [sum_vocabTrialAllSaw1_ge hS hc0 hPc hP1 u j M m ctx'])
      (by linarith [pow_le_one₀ (n := m) hbase_nn hbase_le1])

/-! ### Epoch committed accuracy bound -/

private lemma vocab_one_sub_pow_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (M : ℕ) :
    (1 - x) ^ M ≤ 1 / (1 + (M : ℝ) * x) := by
  have h1 : 1 + (M : ℝ) * x ≤ (1 + x) ^ M := by
    simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) M
  have h3 : (1 - x) ^ M * (1 + x) ^ M ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith))
      (by nlinarith [sq_nonneg x])
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) M)).trans h3

private lemma vocab_one_add_pow_ge_quad {a : ℝ} (ha : 0 ≤ a) :
    ∀ m : ℕ, 1 + (m : ℝ) * a + ((m * (m - 1) : ℕ) : ℝ) / 2 * a ^ 2 ≤ (1 + a) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := vocab_one_add_pow_ge_quad ha m
    have hcoeff : ((m * (m - 1) : ℕ) : ℝ) / 2 + (m : ℝ) = (((m + 1) * m : ℕ) : ℝ) / 2 := by
      have hid : m * (m - 1) + 2 * m = (m + 1) * m := by
        cases m with | zero => rfl | succ n => simp; ring
      have : ((m * (m - 1) : ℕ) : ℝ) + 2 * (m : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by
        exact_mod_cast hid
      linarith
    have hstep := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + a)
    rw [← pow_succ] at hstep
    have hnn : 0 ≤ ((m * (m - 1) : ℕ) : ℝ) / 2 * a ^ 3 := by positivity
    calc 1 + ((m + 1 : ℕ) : ℝ) * a + (((m + 1) * ((m + 1) - 1) : ℕ) : ℝ) / 2 * a ^ 2
        = 1 + ((m : ℝ) + 1) * a + (((m + 1) * m : ℕ) : ℝ) / 2 * a ^ 2 := by push_cast; simp
      _ = (1 + (m : ℝ) * a + ((m * (m - 1) : ℕ) : ℝ) / 2 * a ^ 2) * (1 + a) -
            ((m * (m - 1) : ℕ) : ℝ) / 2 * a ^ 3 := by rw [← hcoeff]; ring
      _ ≤ (1 + a) ^ (m + 1) - 0 := sub_le_sub hstep hnn
      _ = (1 + a) ^ (m + 1) := sub_zero _

private lemma vocab_two_m_mul_rho_pow_le {B m : ℕ} (hB : 3 ≤ B) (hm : 2 ≤ m) :
    2 * (m : ℝ) * ((4 * (B : ℝ)) / (4 * (B : ℝ) + 1)) ^ m ≤ 64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1) := by
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← this]; exact_mod_cast (by omega : 0 < m - 1)
  set a : ℝ := 1 / (4 * (B : ℝ))
  have h1a : 1 + a = (4 * (B : ℝ) + 1) / (4 * (B : ℝ)) := by dsimp [a]; field_simp
  have hquad := vocab_one_add_pow_ge_quad (by positivity : 0 ≤ a) m
  have hmm1 : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hden : (m : ℝ) * ((m : ℝ) - 1) / (32 * (B : ℝ) ^ 2) ≤ (1 + a) ^ m := by
    have : (m : ℝ) * ((m : ℝ) - 1) / (32 * (B : ℝ) ^ 2) = ((m * (m - 1) : ℕ) : ℝ) / 2 * a ^ 2 := by
      rw [hmm1]; dsimp [a]; ring
    linarith [show 0 ≤ 1 + (m : ℝ) * a by positivity]
  have hinv : ((4 * (B : ℝ)) / (4 * (B : ℝ) + 1)) ^ m ≤
      32 * (B : ℝ) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1)) := by
    rw [show (4 * (B : ℝ)) / (4 * (B : ℝ) + 1) = (1 + a)⁻¹ by rw [h1a, inv_div], inv_pow,
      inv_le_iff_one_le_mul₀ (by positivity)]
    calc 1 = (32 * (B : ℝ) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) *
          ((m : ℝ) * ((m : ℝ) - 1) / (32 * (B : ℝ) ^ 2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  calc 2 * (m : ℝ) * ((4 * (B : ℝ)) / (4 * (B : ℝ) + 1)) ^ m
      ≤ 2 * (m : ℝ) * (32 * (B : ℝ) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1) := by field_simp; ring

/-- Epoch-end failure probability bound on `committed u j` for `vocabWitnessH` over `Fin S`. -/
theorem vocabEpoch_committed_bad_le {S k B m : ℕ} (hS : 0 < S) (hk : 1 ≤ k) (hB : 3 ≤ B)
    (hm : 2 ≤ m) (hB0 : 0 < B) {c : ℝ} (hc_lo : 1 / ((m : ℝ) + 10) ≤ c)
    (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S))
    (hPc : ∀ v i, c ≤ P v i) (hP1 : ∀ v, ∑ i : Fin S, P v i = 1) :
    (vocabOrderKSeqPMF S k hS (vocabUniformCtxPMF S k hS) P
        (vocabEpochStart S k B (m + 1))).toMeasure
      {x : Fin (vocabEpochStart S k B (m + 1)) → Fin S | ∃ (u : Fin k → Fin S) (j : Fin S),
        1 / (B : ℝ) < |(((runVocabRecurrent (vocabWitnessH S k B hS hB0)
          (vocabWitnessS₀ S k B hS hB0) (vocabEpochStart S k B (m + 1)) x).committed u j :
            ℕ) + 1 : ℝ) / (B : ℝ) - P u j|} ≤
      ENNReal.ofReal ((S ^ (k + 1) : ℝ) * 96 * (B : ℝ) ^ 3 / ((m : ℝ) - 1)) := by
  classical
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB0
  have hm1 : 1 ≤ m := by omega
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc_lo
  have hc1 : c ≤ 1 := c_le_one_of_bounds hS hc0.le hPc hP1
  have hP0 : ∀ v i, 0 ≤ P v i := fun v i ↦ hc0.le.trans (hPc v i)
  have hPu1 : ∀ v i, P v i ≤ 1 := fun v i ↦
    (Finset.single_le_sum (fun i' _ ↦ hP0 v i') (Finset.mem_univ i)).trans_eq (hP1 v)
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← this]; exact_mod_cast (by omega : 0 < m - 1)
  set ρ : ℝ := (4 * (B : ℝ)) / (4 * (B : ℝ) + 1)
  have hρ0 : 0 ≤ ρ := by positivity
  have h1m_le : (1 - c ^ (k + 1)) ^ vocabWitnessM k B m ≤ 1 / (1 + 4 * (B : ℝ)) := by
    have hMc : 4 * (B : ℝ) ≤ (vocabWitnessM k B m : ℝ) * c ^ (k + 1) := by
      have hpow : 1 / ((m : ℝ) + 10) ^ (k + 1) ≤ c ^ (k + 1) := by
        simpa [one_div_pow] using pow_le_pow_left₀ (by positivity) hc_lo (k + 1)
      have hM_eq : (vocabWitnessM k B m : ℝ) = 4 * (B : ℝ) * ((m : ℝ) + 10) ^ (k + 1) := by
        rw [vocabWitnessM_def]; push_cast; rfl
      calc 4 * (B : ℝ) = (4 * (B : ℝ) * ((m : ℝ) + 10) ^ (k + 1)) *
            (1 / ((m : ℝ) + 10) ^ (k + 1)) := by field_simp
        _ ≤ _ := by rw [hM_eq]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
    exact (vocab_one_sub_pow_le_one_add (pow_nonneg hc0.le _)
      (pow_le_one₀ hc0.le hc1) _).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hq_factor : ρ ≤ 1 - (1 - c ^ (k + 1)) ^ vocabWitnessM k B m := by
    have : 1 - 1 / (1 + 4 * (B : ℝ)) = ρ := by dsimp [ρ]; field_simp; ring
    linarith
  let t_end := vocabEpochStart S k B (m + 1); let ν := vocabUniformCtxPMF S k hS
  have hka : ∀ (u : Fin k → Fin S) (j : Fin S) (b : Fin (B - 1)),
      k ≤ vocabEpochStart S k B m + vocabSlotOffset S k B m u j b.1 := fun _ _ _ ↦ by
    have := (vocabEpochStart_strictMono hS hk hB).monotone hm1
    rw [vocabEpochStart_one] at this; omega
  have hle : ∀ (u : Fin k → Fin S) (j : Fin S) (b : Fin (B - 1)),
      vocabEpochStart S k B m + vocabSlotOffset S k B m u j b.1 +
        vocabWitnessN B m (b.1 + 1) * vocabWitnessTrialLen k B m ≤ t_end := fun u j b ↦ by
    have := vocabSlotInEpoch_le (S := S) (k := k) (B := B) hm1 u j b
    have : t_end = vocabEpochStart S k B m + vocabWitnessEpochLen S k B m :=
      vocabEpochStart_succ S k B m
    omega
  let ev (u : Fin k → Fin S) (j : Fin S) (b : Fin (B - 1)) (x : Fin t_end → Fin S) : Bool :=
    anyVocabTrialPasses u j m (vocabWitnessW k B m)
      (vocabLastContext S k _ (hka u j b) (fun i ↦ x ⟨i.1,
        lt_of_lt_of_le i.2 (le_trans (Nat.le_add_right _ _) (hle u j b))⟩))
      (vocabWitnessN B m (b.1 + 1))
      (fun i ↦ x ⟨vocabEpochStart S k B m + vocabSlotOffset S k B m u j b.1 + i.1,
        lt_of_lt_of_le (Nat.add_lt_add_left i.2 _) (hle u j b)⟩)
  let E_set : (Fin k → Fin S) → Fin S → Fin (B - 1) → Set (Fin t_end → Fin S) := fun u j b ↦
    if P u j < (b.1 + 1 : ℝ) / (B : ℝ) then {x | ev u j b x = true}
    else if (b.1 + 2 : ℝ) / (B : ℝ) < P u j then {x | ev u j b x = false}
    else ∅
  have hsub : {x : Fin t_end → Fin S | ∃ (u : Fin k → Fin S) (j : Fin S),
        1 / (B : ℝ) < |(((runVocabRecurrent (vocabWitnessH S k B hS hB0)
          (vocabWitnessS₀ S k B hS hB0) t_end x).committed u j : ℕ) + 1 : ℝ) / (B : ℝ) -
          P u j|} ⊆
      ⋃ p : (Fin k → Fin S) × Fin S × Fin (B - 1), E_set p.1 p.2.1 p.2.2 := by
    intro x ⟨u, j, huj⟩
    set s_end := runVocabRecurrent (vocabWitnessH S k B hS hB0)
      (vocabWitnessS₀ S k B hS hB0) t_end x
    have hspec := runVocabRecurrent_vocabEpoch_committed_spec hS hk hB hm1 hB0 x u j
    dsimp only at hspec
    rcases lt_abs.mp huj with hhi | hlo
    · have hp_lt : P u j < ((s_end.committed u j : ℕ) : ℝ) / (B : ℝ) := by
        rw [lt_div_iff₀ hB_pos]
        have hhi' : 1 / (B : ℝ) * (B : ℝ) <
            (((s_end.committed u j : ℕ) + 1 : ℝ) / (B : ℝ) - P u j) * (B : ℝ) :=
          mul_lt_mul_of_pos_right hhi hB_pos
        rw [div_mul_cancel₀ _ hB_pos.ne', sub_mul, div_mul_cancel₀ _ hB_pos.ne'] at hhi'; linarith
      have hj_pos : 1 ≤ (s_end.committed u j : ℕ) := by
        by_contra h0; have h0' : (s_end.committed u j : ℕ) = 0 := by omega
        rw [h0', Nat.cast_zero, zero_div] at hp_lt; linarith [hP0 u j]
      obtain ⟨b, hb_eq, hb_pass⟩ := hspec.1 hj_pos
      refine Set.mem_iUnion.mpr ⟨(u, j, b), ?_⟩
      have hcond : P u j < (b.1 + 1 : ℝ) / (B : ℝ) := by
        rw [← hb_eq] at hp_lt; push_cast at hp_lt ⊢; exact hp_lt
      simp only [E_set, hcond, ↓reduceIte]; exact hb_pass
    · have hp_gt : (((s_end.committed u j : ℕ) : ℝ) + 2) / (B : ℝ) < P u j := by
        have hlo' : 1 / (B : ℝ) * (B : ℝ) <
            (P u j - ((s_end.committed u j : ℕ) + 1 : ℝ) / (B : ℝ)) * (B : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith) hB_pos
        rw [div_mul_cancel₀ _ hB_pos.ne', sub_mul, div_mul_cancel₀ _ hB_pos.ne'] at hlo'
        rw [div_lt_iff₀ hB_pos]; linarith
      have hj_lt : (s_end.committed u j : ℕ) + 2 < B := by
        have : (((s_end.committed u j : ℕ) + 2 : ℕ) : ℝ) / (B : ℝ) < 1 := by
          push_cast; exact hp_gt.trans_le (hPu1 u j)
        rw [div_lt_one hB_pos] at this; exact_mod_cast this
      let b : Fin (B - 1) := ⟨(s_end.committed u j : ℕ), by omega⟩
      refine Set.mem_iUnion.mpr ⟨(u, j, b), ?_⟩
      have hcond1 : ¬ (P u j < (b.1 + 1 : ℝ) / (B : ℝ)) := not_lt.mpr
        ((div_le_div_of_nonneg_right (by linarith) hB_pos.le).trans hp_gt.le)
      have hcond2 : (b.1 + 2 : ℝ) / (B : ℝ) < P u j := hp_gt
      simp only [E_set, hcond1, hcond2, ↓reduceIte]; change ev u j b x = false
      by_contra hne
      have hle_j : b.1 + 1 ≤ (s_end.committed u j : ℕ) :=
        hspec.2 b (Bool.eq_true_of_not_eq_false hne)
      dsimp [b] at hle_j; omega
  have hpair : ∀ (u : Fin k → Fin S) (j : Fin S) (b : Fin (B - 1)),
      (vocabOrderKSeqPMF S k hS ν P t_end).toMeasure (E_set u j b) ≤
        ENNReal.ofReal (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1)) := by
    intro u j b
    by_cases h1 : P u j < (b.1 + 1 : ℝ) / (B : ℝ)
    · simp only [E_set, h1, ↓reduceIte]
      have hp_ρ : P u j ≤ ρ := by
        have hb1 : (b.1 + 1 : ℝ) / (B : ℝ) ≤ ((B : ℝ) - 1) / (B : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hB_pos.le
          have : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [← this]; exact_mod_cast (by omega : b.1 + 1 ≤ B - 1)
        have hBρ : ((B : ℝ) - 1) / (B : ℝ) ≤ ρ := by
          dsimp [ρ]; rw [div_le_div_iff₀ hB_pos (by positivity)]; nlinarith
        exact h1.le.trans (hb1.trans hBρ)
      have hrat_ρ : (2 * (B : ℝ)) * P u j / (2 * (b.1 : ℝ) + 3) ≤ ρ := by
        have hlt2 : (2 * (B : ℝ)) * P u j ≤ 2 * (b.1 : ℝ) + 2 := by
          have := (lt_div_iff₀ hB_pos).mp h1; linarith
        have h2b_le : (2 * (b.1 : ℝ) + 2) / (2 * (b.1 : ℝ) + 3) ≤ ρ := by
          dsimp [ρ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hb_le : (b.1 : ℝ) ≤ (B : ℝ) - 2 := by
            have : ((B - 2 : ℕ) : ℝ) = (B : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
            rw [← this]; exact_mod_cast (by omega : b.1 ≤ B - 2)
          nlinarith
        exact (div_le_div_of_nonneg_right hlt2 (by positivity)).trans h2b_le
      have hN_le : (vocabWitnessN B m (b.1 + 1) : ℝ) ≤
          (m : ℝ) * (((2 * (B : ℝ)) / (2 * (b.1 : ℝ) + 3)) ^ m + 1) := by
        rw [vocabWitnessN_def]; push_cast; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hdiv : (((2 * B) ^ m / (2 * (b.1 + 1) + 1) ^ m : ℕ) : ℝ) ≤
            ((2 * (B : ℝ)) / (2 * (b.1 : ℝ) + 3)) ^ m := by
          rw [div_pow]; convert (Nat.cast_div_le : _ ≤ (((2 * B) ^ m : ℕ) : ℝ) / _) using 2 <;>
            push_cast <;> ring
        linarith
      have hNb_le : (vocabWitnessN B m (b.1 + 1) : ℝ) * P u j ^ m ≤ 2 * (m : ℝ) * ρ ^ m := by
        calc (vocabWitnessN B m (b.1 + 1) : ℝ) * P u j ^ m
            ≤ (m : ℝ) * (((2 * (B : ℝ)) / (2 * (b.1 : ℝ) + 3)) ^ m + 1) * P u j ^ m :=
              mul_le_mul_of_nonneg_right hN_le (pow_nonneg (hP0 u j) m)
          _ = (m : ℝ) * (((2 * (B : ℝ)) * P u j / (2 * (b.1 : ℝ) + 3)) ^ m + P u j ^ m) := by
              rw [mul_assoc (m : ℝ), add_mul, one_mul, ← mul_pow, div_mul_eq_mul_div]
          _ ≤ (m : ℝ) * (ρ ^ m + ρ ^ m) := mul_le_mul_of_nonneg_left (add_le_add
              (pow_le_pow_left₀ (by positivity [hP0 u j]) hrat_ρ m)
              (pow_le_pow_left₀ (hP0 u j) hp_ρ m)) (by positivity)
          _ = 2 * (m : ℝ) * ρ ^ m := by ring
      refine (vocabOrderKSeqPMF_subblock_le hS (hka u j b) (hle u j b) ν P
        (fun ctx z ↦ anyVocabTrialPasses u j m (vocabWitnessW k B m) ctx
          (vocabWitnessN B m (b.1 + 1)) z)
        (fun ctx ↦ (sum_anyVocabTrialPasses_le hS P hP0 hP1 u j m (vocabWitnessW k B m) _
          ctx).trans (hNb_le.trans (vocab_two_m_mul_rho_pow_le hB hm)))).trans_eq rfl
    · by_cases h2 : (b.1 + 2 : ℝ) / (B : ℝ) < P u j
      · simp only [E_set, h1, ↓reduceIte, h2]
        have hq_ge : (2 * (b.1 : ℝ) + 3) / (2 * (B : ℝ)) ≤
            P u j * (1 - (1 - c ^ (k + 1)) ^ vocabWitnessM k B m) := by
          have hb_le : (b.1 : ℝ) ≤ (B : ℝ) - 2 := by
            have : ((B - 2 : ℕ) : ℝ) = (B : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
            rw [← this]; exact_mod_cast (by omega : b.1 ≤ B - 2)
          have h12 : ((2 * (b.1 : ℝ) + 3) / (2 * (B : ℝ))) ≤ ((b.1 + 2 : ℝ) / (B : ℝ)) * ρ := by
            dsimp [ρ]; rw [div_mul_div_comm,
              div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          exact h12.trans (mul_le_mul h2.le hq_factor hρ0 (le_trans (by positivity) h2.le))
        have hN_ge : (m : ℝ) * ((2 * (B : ℝ)) / (2 * (b.1 : ℝ) + 3)) ^ m ≤
            (vocabWitnessN B m (b.1 + 1) : ℝ) := by
          rw [vocabWitnessN_def]; push_cast; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hlt : (2 * B) ^ m < ((2 * B) ^ m / (2 * (b.1 + 1) + 1) ^ m + 1) *
              (2 * (b.1 + 1) + 1) ^ m := by
            have := Nat.lt_mul_div_succ ((2 * B) ^ m)
              (by positivity : 0 < (2 * (b.1 + 1) + 1) ^ m)
            linarith [Nat.div_add_mod ((2 * B) ^ m) ((2 * (b.1 + 1) + 1) ^ m),
              Nat.mod_lt ((2 * B) ^ m) (by positivity : 0 < (2 * (b.1 + 1) + 1) ^ m)]
          have hlt_r : ((2 * (B : ℝ)) ^ m : ℝ) <
              ((((2 * B) ^ m / (2 * (b.1 + 1) + 1) ^ m : ℕ) : ℝ) + 1) *
                ((2 * (b.1 : ℝ) + 3) ^ m : ℝ) := by exact_mod_cast hlt
          rw [div_pow, div_le_iff₀ (by positivity)]; exact hlt_r.le
        have hm_le_prod : (m : ℝ) ≤ (vocabWitnessN B m (b.1 + 1) : ℝ) *
            (P u j * (1 - (1 - c ^ (k + 1)) ^ vocabWitnessM k B m)) ^ m := by
          calc (m : ℝ) = (m : ℝ) * ((2 * (B : ℝ)) / (2 * (b.1 : ℝ) + 3)) ^ m *
                ((2 * (b.1 : ℝ) + 3) / (2 * (B : ℝ))) ^ m := by rw [div_pow, div_pow]; field_simp
            _ ≤ _ := mul_le_mul hN_ge (pow_le_pow_left₀ (by positivity) hq_ge m)
                (by positivity) (by positivity)
        have hq_nn : 0 ≤ P u j * (1 - (1 - c ^ (k + 1)) ^ vocabWitnessM k B m) :=
          le_trans (by positivity) hq_ge
        have h1ck_nn : 0 ≤ 1 - c ^ (k + 1) := sub_nonneg.mpr (pow_le_one₀ hc0.le hc1)
        have hpow_le1 : (1 - c ^ (k + 1)) ^ vocabWitnessM k B m ≤ 1 :=
          pow_le_one₀ h1ck_nn (sub_le_self 1 (pow_nonneg hc0.le (k + 1)))
        have hq_le1 : P u j * (1 - (1 - c ^ (k + 1)) ^ vocabWitnessM k B m) ≤ 1 :=
          (mul_le_mul (hPu1 u j) (sub_le_self _ (pow_nonneg h1ck_nn _))
            (sub_nonneg.mpr hpow_le1) zero_le_one).trans_eq (one_mul 1)
        have hpow_le : (1 - (P u j * (1 - (1 - c ^ (k + 1)) ^ vocabWitnessM k B m)) ^ m) ^
              vocabWitnessN B m (b.1 + 1) ≤ 64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1) := by
          refine (vocab_one_sub_pow_le_one_add (pow_nonneg hq_nn m)
            (pow_le_one₀ hq_nn hq_le1) _).trans ?_
          have h1m : 1 / (1 + (m : ℝ)) ≤ 64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1) := by
            rw [div_le_div_iff₀ (by positivity) hm_sub_pos]
            have hB1 : (1 : ℝ) ≤ 64 * (B : ℝ) ^ 2 := by
              have hB3_r : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
              nlinarith
            nlinarith
          exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans h1m
        rw [show {x : Fin t_end → Fin S | ev u j b x = false} =
            {x : Fin t_end → Fin S | (! anyVocabTrialPasses u j m (vocabWitnessW k B m)
              (vocabLastContext S k _ (hka u j b) (fun i ↦ x ⟨i.1,
                lt_of_lt_of_le i.2 (le_trans (Nat.le_add_right _ _) (hle u j b))⟩))
              (vocabWitnessN B m (b.1 + 1))
              (fun i ↦ x ⟨vocabEpochStart S k B m + vocabSlotOffset S k B m u j b.1 + i.1,
                lt_of_lt_of_le (Nat.add_lt_add_left i.2 _) (hle u j b)⟩)) = true} from by
          ext x; simp [ev]]
        refine (vocabOrderKSeqPMF_subblock_le hS (hka u j b) (hle u j b) ν P
          (fun ctx z ↦ ! anyVocabTrialPasses u j m (vocabWitnessW k B m) ctx
            (vocabWitnessN B m (b.1 + 1)) z)
          (fun ctx ↦ ?_)).trans (ENNReal.ofReal_le_ofReal hpow_le)
        · simp only [Bool.not_eq_true']
          exact sum_not_anyVocabTrialPasses_le hS hc0.le hPc hP1 u j m (vocabWitnessM k B m) _ ctx
      · simp [E_set, h1, h2]
  calc (vocabOrderKSeqPMF S k hS ν P t_end).toMeasure {x | ∃ (u : Fin k → Fin S) (j : Fin S),
        1 / (B : ℝ) < |(((runVocabRecurrent (vocabWitnessH S k B hS hB0)
          (vocabWitnessS₀ S k B hS hB0) t_end x).committed u j : ℕ) + 1 : ℝ) / (B : ℝ) -
          P u j|}
      ≤ (vocabOrderKSeqPMF S k hS ν P t_end).toMeasure
          (⋃ p : (Fin k → Fin S) × Fin S × Fin (B - 1), E_set p.1 p.2.1 p.2.2) :=
        measure_mono hsub
    _ ≤ ∑' p : (Fin k → Fin S) × Fin S × Fin (B - 1),
          (vocabOrderKSeqPMF S k hS ν P t_end).toMeasure (E_set p.1 p.2.1 p.2.2) :=
        measure_iUnion_le _
    _ = ∑ p : (Fin k → Fin S) × Fin S × Fin (B - 1),
          (vocabOrderKSeqPMF S k hS ν P t_end).toMeasure (E_set p.1 p.2.1 p.2.2) :=
        tsum_fintype _
    _ ≤ ∑ _ : (Fin k → Fin S) × Fin S × Fin (B - 1),
          ENNReal.ofReal (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1)) :=
        Finset.sum_le_sum fun p _ ↦ hpair p.1 p.2.1 p.2.2
    _ = ENNReal.ofReal ((S ^ (k + 1) : ℝ) * ((B - 1 : ℕ) : ℝ) *
          (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; simp only [Nat.cast_mul, Nat.cast_pow, pow_succ]; ring
    _ ≤ ENNReal.ofReal ((S ^ (k + 1) : ℝ) * 96 * (B : ℝ) ^ 3 / ((m : ℝ) - 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hBm1 : ((B - 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast Nat.sub_le B 1
        have h64 : (S ^ (k + 1) : ℝ) * ((B - 1 : ℕ) : ℝ) * (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1)) ≤
            (S ^ (k + 1) : ℝ) * (B : ℝ) * (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBm1 (by positivity)) (by positivity)
        have h96 : (S ^ (k + 1) : ℝ) * (B : ℝ) * (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1)) ≤
            (S ^ (k + 1) : ℝ) * 96 * (B : ℝ) ^ 3 / ((m : ℝ) - 1) := by
          rw [show (S ^ (k + 1) : ℝ) * (B : ℝ) * (64 * (B : ℝ) ^ 2 / ((m : ℝ) - 1)) =
            (S ^ (k + 1) : ℝ) * 64 * (B : ℝ) ^ 3 / ((m : ℝ) - 1) by ring]
          have hnn : (0 : ℝ) ≤ (S ^ (k + 1) : ℝ) * (B : ℝ) ^ 3 := by positivity
          exact div_le_div_of_nonneg_right (by linarith) hm_sub_pos.le
        exact h64.trans h96

/-! ### Arbitrary-`β` Dirichlet tail bound and explicit finite-state recurrent witnesses -/

/-- For any `0 < S`, `0 < β`, and `0 < δ`, there exists `c > 0` with `c ≤ 1 / (S : ℝ)` such
that `vocabDirichletKernelPriorK S k β` assigns mass at most `ENNReal.ofReal δ` to kernels
having some entry strictly below `c`. -/
theorem vocabDirichletKernelPriorK_tail_le {S k : ℕ} (hS : 0 < S) {β δ : ℝ} (hβ : 0 < β)
    (hδ : 0 < δ) :
    ∃ c > 0, c ≤ 1 / (S : ℝ) ∧
      vocabDirichletKernelPriorK S k β
          {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S) |
            ∃ (u : Fin k → Fin S) (j : Fin S), P u j < c} ≤
        ENNReal.ofReal δ := by
  let μ := vocabDirichletKernelPriorK S k β
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_vocabDirichletKernelPriorK hS hβ
  let A : ℕ → Set ((Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) := fun n ↦
    {P | ∃ (u : Fin k → Fin S) (j : Fin S), P u j < 1 / ((n : ℝ) + 1)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ by
    rw [show A n = ⋃ u : Fin k → Fin S, ⋃ j : Fin S,
        {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S) | P u j < 1 / ((n : ℝ) + 1)} by
      ext P; simp [A]]
    exact MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun j ↦ measurableSet_Iio.preimage
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp (measurable_pi_apply u))
  have hA_anti : Antitone A := fun m n hmn P ⟨u, j, huj⟩ ↦ ⟨u, j, huj.trans_le
    (one_div_le_one_div_of_le (by positivity) (by gcongr : (m : ℝ) + 1 ≤ (n : ℝ) + 1))⟩
  have h_inter_sub : (⋂ n : ℕ, A n) ⊆ {P | ¬ ∀ (u : Fin k → Fin S) (j : Fin S), 0 < P u j} := by
    intro P hP hpos
    choose fn hfn using fun p : (Fin k → Fin S) × Fin S ↦ exists_nat_one_div_lt (hpos p.1 p.2)
    let N : ℕ := Finset.univ.sup fn
    obtain ⟨u, j, huj⟩ := Set.mem_iInter.mp hP N
    have hleN : fn (u, j) ≤ N := Finset.le_sup (Finset.mem_univ (u, j))
    have h1 : 1 / ((N : ℝ) + 1) ≤ 1 / ((fn (u, j) : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr : (fn (u, j) : ℝ) + 1 ≤ (N : ℝ) + 1)
    linarith [hfn (u, j)]
  have h_inter_zero : μ (⋂ n : ℕ, A n) = 0 :=
    measure_mono_null h_inter_sub (ae_iff.mp (ae_pos_vocabDirichletKernelPriorK hS hβ))
  have htend : Filter.Tendsto (fun n ↦ μ (A n)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, h_inter_zero] using
      MeasureTheory.tendsto_measure_iInter_atTop (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
        ⟨0, measure_ne_top μ (A 0)⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp htend
    (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ))
  let N := max N₀ S
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  refine ⟨1 / ((N : ℝ) + 1), by positivity, ?_, hN₀ N (le_max_left _ _)⟩
  exact one_div_le_one_div_of_le hS_pos
    (le_trans (Nat.cast_le.mpr (le_max_right N₀ S)) (by linarith))

/-- Explicit finite-state time-varying recurrent witness over `Fin S` establishing joint
non-vacuity of `VocabFiniteStateRecurrentHighProbConvergence` for every `0 < S`, `1 ≤ k`,
`0 < β`, and `0 < ε`. -/
theorem exists_high_prob_vocabFiniteStateRecurrent_witness {S k : ℕ} (hS : 0 < S) (hk : 1 ≤ k)
    {β ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε) :
    ∃ (State : Type) (_ : Fintype State) (_ : Nonempty State)
      (h : ℕ → State → Fin S → State) (g : ℕ → State → Fin S → ℝ) (s₀ : State),
      (∀ t s j, 0 ≤ g t s j) ∧ (∀ t s, ∑ j : Fin S, g t s j = 1) ∧
      VocabFiniteStateRecurrentHighProbConvergence S k β ε hS h g s₀ := by
  let B := Nat.ceil (4 * ((S : ℝ) + 1) / ε) + 3
  have hB3 : 3 ≤ B := by omega
  have hB0 : 0 < B := by omega
  have hB_real : (0 : ℝ) < B := by exact_mod_cast hB0
  have hinvB : ((S : ℝ) + 1) / (B : ℝ) ≤ ε / 4 := by
    have h1 : 4 * ((S : ℝ) + 1) / ε ≤ (B : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (4 * ((S : ℝ) + 1) / ε) ≤ B))
    rw [div_le_iff₀ hε0] at h1
    rw [div_le_div_iff₀ hB_real (by norm_num : (0 : ℝ) < 4)]; linarith
  let : Fintype VocabProbeState := Fintype.ofEquiv (Fin 3) vocabProbeStateEquiv.symm
  let instS : Fintype (VocabRecurrentEstState S k B) :=
    Fintype.ofEquiv _ (vocabRecurrentEstStateEquiv S k B).symm
  refine ⟨VocabRecurrentEstState S k B, instS, ⟨vocabWitnessS₀ S k B hS hB0⟩,
    vocabWitnessH S k B hS hB0, vocabWitnessG S k B hS, vocabWitnessS₀ S k B hS hB0,
    fun t s j ↦ vocabWitnessG_nonneg S k B hS t s j,
    fun t s ↦ vocabWitnessG_sum S k B hS t s, ?_⟩
  rw [vocabFiniteStateRecurrentHighProbConvergence_iff]
  intro δ hδ
  classical
  obtain ⟨c, hc0, hc_S, hc_tail⟩ :=
    vocabDirichletKernelPriorK_tail_le (S := S) (k := k) hS hβ (by positivity : 0 < δ / 3)
  have hcS : (S : ℝ) * c ≤ 1 := by
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    calc (S : ℝ) * c ≤ (S : ℝ) * (1 / (S : ℝ)) := mul_le_mul_of_nonneg_left hc_S hS_pos.le
      _ = 1 := mul_one_div_cancel hS_pos.ne'
  let m'₀ :=
    max 2 (max (Nat.ceil (1 / c)) (Nat.ceil ((S ^ (k + 1) : ℝ) * 288 * (B : ℝ) ^ 3 / δ) + 2))
  let m₀ := m'₀ + 1
  obtain ⟨T_lln, hT_lln_k, hT_lln⟩ := vocabLaplacianProb_bad_measure_le hS hk hβ hc0 hcS
    (by positivity : 0 < ε / 2) (by positivity : 0 < δ / 3)
  refine ⟨max T_lln (vocabEpochStart S k B m₀), fun t htT ht_k ↦ ?_⟩
  have ht_lln : T_lln ≤ t := (le_max_left _ _).trans htT
  have hkt : k ≤ t := hT_lln_k.trans ht_lln
  have ht_ep : vocabEpochStart S k B m₀ ≤ t + k := ((le_max_right _ _).trans htT).trans (by omega)
  let m := vocabEpochIndex S k B (t + k)
  obtain ⟨hlo, hhi⟩ := vocabEpochIndex_spec hS hk hB3 (t + k)
  have hm_ge : m₀ ≤ m := by
    by_contra hlt
    exact absurd ht_ep (not_le.mpr (lt_of_lt_of_le hhi
      ((vocabEpochStart_strictMono hS hk hB3).monotone (by omega : m + 1 ≤ m₀))))
  obtain ⟨m', hm'_succ⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  change vocabEpochStart S k B m ≤ t + k at hlo
  change t + k < vocabEpochStart S k B (m + 1) at hhi
  rw [hm'_succ] at hm_ge hlo hhi
  have hm'_ge : m'₀ ≤ m' := by omega
  have hm'2 : 2 ≤ m' := (le_max_left _ _).trans hm'_ge
  have hc_lo : 1 / ((m' : ℝ) + 10) ≤ c := by
    have h1c : 1 / c ≤ (m' : ℝ) := (Nat.le_ceil (1 / c)).trans
      (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hm'_ge)
    exact (one_div_le hc0 (by positivity)).mp (h1c.trans (by linarith))
  have h_ep_err : (S ^ (k + 1) : ℝ) * 96 * (B : ℝ) ^ 3 / ((m' : ℝ) - 1) ≤ δ / 3 := by
    have hm1_sub : ((m' - 1 : ℕ) : ℝ) = (m' : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm1_pos : (0 : ℝ) < (m' : ℝ) - 1 := by
      rw [← hm1_sub]; exact_mod_cast (by omega : 0 < m' - 1)
    have h1 : Nat.ceil ((S ^ (k + 1) : ℝ) * 288 * (B : ℝ) ^ 3 / δ) + 2 ≤ m' :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hm'_ge
    have hceil : (S ^ (k + 1) : ℝ) * 288 * (B : ℝ) ^ 3 / δ ≤ (m' : ℝ) - 1 :=
      (Nat.le_ceil _).trans (by rw [← hm1_sub]; exact_mod_cast (by omega :
        Nat.ceil ((S ^ (k + 1) : ℝ) * 288 * (B : ℝ) ^ 3 / δ) ≤ m' - 1))
    rw [div_le_iff₀ hm1_pos]; rw [div_le_iff₀ hδ] at hceil; linarith
  let μ := vocabDirichletKernelPriorK S k β
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_vocabDirichletKernelPriorK hS hβ
  let Ec₀ : Set ((Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) :=
    {P | ∀ (u : Fin k → Fin S) (j : Fin S), c ≤ P u j}
  let Esum : Set ((Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) :=
    {P | ∀ u : Fin k → Fin S, ∑ j : Fin S, P u j = 1}
  have hEc₀ : MeasurableSet Ec₀ := by
    rw [show Ec₀ = ⋂ u : Fin k → Fin S, ⋂ j : Fin S,
        {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S) | c ≤ P u j} by ext P; simp [Ec₀]]
    exact MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun j ↦ measurableSet_Ici.preimage
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp (measurable_pi_apply u))
  have hEsum : MeasurableSet Esum := by
    rw [show Esum = ⋂ u : Fin k → Fin S,
        {P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S) | ∑ j : Fin S, P u j = 1} by
      ext P; simp [Esum]]
    exact MeasurableSet.iInter fun u ↦ (measurableSet_singleton 1).preimage
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable.comp (measurable_pi_apply u))
  let Ec := Ec₀ ∩ Esum
  have hEc : MeasurableSet Ec := hEc₀.inter hEsum
  have hEcc_le : μ Ecᶜ ≤ ENNReal.ofReal (δ / 3) := by
    have hsub : Ecᶜ ⊆ {P | ∃ (u : Fin k → Fin S) (j : Fin S), P u j < c} ∪
        {P | ¬ ∀ u : Fin k → Fin S, ∑ j : Fin S, P u j = 1} := fun P hP ↦ by
      by_cases h1 : ∀ (u : Fin k → Fin S) (j : Fin S), c ≤ P u j
      · exact Or.inr fun h2 ↦ hP ⟨h1, h2⟩
      · push Not at h1; exact Or.inl h1
    calc μ Ecᶜ ≤ μ ({P | ∃ u j, P u j < c} ∪ {P | ¬ ∀ u, ∑ j, P u j = 1}) := measure_mono hsub
      _ ≤ μ {P | ∃ u j, P u j < c} + μ {P | ¬ ∀ u, ∑ j, P u j = 1} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ / 3) + 0 :=
          add_le_add hc_tail (ae_iff.mp (ae_sum_eq_one_vocabDirichletKernelPriorK hS hβ)).le
      _ = ENNReal.ofReal (δ / 3) := add_zero _
  let ν := vocabUniformCtxPMF S k hS
  let bad (P : (Fin k → Fin S) → EuclideanSpace ℝ (Fin S)) : Set (Fin (t + k) → Fin S) :=
    {x | ∃ j : Fin S, ε < |vocabWitnessG S k B hS (t + k)
        (runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0) (t + k) x) j -
      vocabLaplacianProb S k (t + k) ht_k β x j|}
  have hEc_bound : ∀ P ∈ Ec, (vocabOrderKSeqPMF S k hS ν P (t + k)).toMeasure (bad P) ≤
      ENNReal.ofReal (2 * δ / 3) := by
    intro P ⟨hPc, hP1⟩
    let bad1 : Set (Fin (vocabEpochStart S k B (m' + 1)) → Fin S) :=
      {x' | ∃ (u : Fin k → Fin S) (j : Fin S), 1 / (B : ℝ) <
        |(((runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0)
          (vocabEpochStart S k B (m' + 1)) x').committed u j : ℕ) + 1 : ℝ) / (B : ℝ) -
          P u j|}
    let bad2 : Set (Fin t → Fin S) :=
      {y | ∃ (u : Fin k → Fin S) (j : Fin S), ε / 2 <
        |vocabLaplacianProb S k (t + k) ht_k β (vocabAppendSeq y u) j - P u j|}
    have hkm : k ≤ vocabEpochStart S k B (m' + 1) := by
      have := (vocabEpochStart_strictMono hS hk hB3).monotone (by omega : 1 ≤ m' + 1)
      rw [vocabEpochStart_one] at this; exact this
    have hsub : bad P ⊆
        {x | (fun i : Fin (vocabEpochStart S k B (m' + 1)) ↦
          x ⟨i.1, lt_of_lt_of_le i.2 hlo⟩) ∈ bad1} ∪
        {x | (fun i : Fin t ↦ x ⟨i.1, lt_of_lt_of_le i.2 (by omega : t ≤ t + k)⟩) ∈ bad2} := by
      intro x ⟨j, hj⟩
      by_contra hnot; rw [Set.mem_union, not_or] at hnot
      let y : Fin t → Fin S := vocabPrefixOf t k x; let u : Fin k → Fin S := vocabSuffixOf t k x
      have hxy : vocabAppendSeq y u = x := vocabAppendSeq_prefix_suffix t k x
      have hlast : (runVocabRecurrent (vocabWitnessH S k B hS hB0)
          (vocabWitnessS₀ S k B hS hB0) (t + k) x).lastCtx = u := by
        rw [runVocabRecurrent_vocabWitnessH_lastCtx_ge hS ht_k hB0 x]
        funext r; rw [vocabLastContext_apply]; dsimp only [u, vocabSuffixOf]
        exact congrArg x (Fin.ext (by dsimp; omega))
      have hcomm := runVocabRecurrent_vocabWitnessH_committed_of_epoch hS hk hB3
        (by omega : 1 ≤ m' + 1) hB0 hlo hhi x
      have hdiff : ∀ i : Fin S,
          |(((runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0)
            (t + k) x).committed (runVocabRecurrent (vocabWitnessH S k B hS hB0)
              (vocabWitnessS₀ S k B hS hB0) (t + k) x).lastCtx i : ℕ) + 1 : ℝ) / (B : ℝ) -
            P u i| ≤ 1 / (B : ℝ) := fun i ↦ by
        rw [hlast, hcomm]; by_contra hlt; exact hnot.1 ⟨u, i, not_le.mp hlt⟩
      have h1 : |vocabWitnessG S k B hS (t + k)
            (runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0) (t + k) x)
            j - P u j| ≤ ε / 4 :=
        (vocabWitnessG_sub_le hS (t + k) _ (P u) hdiff (hP1 u) j).trans hinvB
      have h2 : |vocabLaplacianProb S k (t + k) ht_k β x j - P u j| ≤ ε / 2 := by
        rw [← hxy]; by_contra hlt; exact hnot.2 ⟨u, j, not_le.mp hlt⟩
      have htri := abs_sub_le (vocabWitnessG S k B hS (t + k)
          (runVocabRecurrent (vocabWitnessH S k B hS hB0) (vocabWitnessS₀ S k B hS hB0) (t +
            k) x) j)
        (P u j) (vocabLaplacianProb S k (t + k) ht_k β x j)
      rw [abs_sub_comm (P u j)] at htri; linarith
    have hm1_ep : (vocabOrderKSeqPMF S k hS ν P (t + k)).toMeasure
          {x | (fun i : Fin (vocabEpochStart S k B (m' + 1)) ↦
            x ⟨i.1, lt_of_lt_of_le i.2 hlo⟩) ∈ bad1} ≤ ENNReal.ofReal (δ / 3) := by
      rw [vocabOrderKSeqPMF_prefix_eq hS hkm hlo ν P bad1]
      exact (vocabEpoch_committed_bad_le hS hk hB3 hm'2 hB0 hc_lo P hPc hP1).trans
        (ENNReal.ofReal_le_ofReal h_ep_err)
    have hm2_lln : (vocabOrderKSeqPMF S k hS ν P (t + k)).toMeasure
          {x | (fun i : Fin t ↦ x ⟨i.1, lt_of_lt_of_le i.2 (by omega : t ≤ t + k)⟩) ∈ bad2} ≤
        ENNReal.ofReal (δ / 3) := by
      rw [vocabOrderKSeqPMF_prefix_eq hS hkt (by omega : t ≤ t + k) ν P bad2]
      exact hT_lln t ht_lln ht_k P hPc hP1
    calc (vocabOrderKSeqPMF S k hS ν P (t + k)).toMeasure (bad P)
        ≤ (vocabOrderKSeqPMF S k hS ν P (t + k)).toMeasure _ := measure_mono hsub
      _ ≤ _ + _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) := add_le_add hm1_ep hm2_lln
      _ = ENNReal.ofReal (2 * δ / 3) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hprob : ∀ P, (vocabOrderKSeqPMF S k hS ν P (t + k)).toMeasure (bad P) ≤ 1 := fun P ↦
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  calc ∫⁻ P, (vocabOrderKSeqPMF S k hS ν P (t + k)).toMeasure (bad P) ∂μ
      = (∫⁻ P in Ec, (vocabOrderKSeqPMF S k hS ν P (t + k)).toMeasure (bad P) ∂μ) +
        (∫⁻ P in Ecᶜ, (vocabOrderKSeqPMF S k hS ν P (t + k)).toMeasure (bad P) ∂μ) :=
          (lintegral_add_compl _ hEc).symm
    _ ≤ (∫⁻ _ in Ec, ENNReal.ofReal (2 * δ / 3) ∂μ) + (∫⁻ _ in Ecᶜ, (1 : ENNReal) ∂μ) :=
          add_le_add (setLIntegral_mono' hEc hEc_bound)
            (setLIntegral_mono' hEc.compl fun P _ ↦ hprob P)
    _ = ENNReal.ofReal (2 * δ / 3) * μ Ec + 1 * μ Ecᶜ := by simp_rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (2 * δ / 3) * 1 + ENNReal.ofReal (δ / 3) := by
          rw [one_mul]; exact add_le_add (mul_le_mul_of_nonneg_left
            ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) zero_le) hEcc_le
    _ = ENNReal.ofReal δ := by
          rw [mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- Joint non-vacuity witness for the hypotheses of `vocab_recurrent_lower_bound_high_prob`
and `vocab_recurrent_card_state_lower_bound` (`appendix.tex:496` Remark) for all `2 ≤ S`, `1 ≤ k`,
`0 < β`, and `0 < ε`. -/
theorem exists_nonvacuous_vocab_recurrent_lower_bound_hypotheses {S k : ℕ} (hS : 2 ≤ S)
    (hk : 1 ≤ k) {β ε : ℝ} (hβ : 0 < β) (hε0 : 0 < ε) :
    ∃ (State : Type) (_ : Fintype State) (d p : ℕ)
      (h : ℕ → State → Fin S → State) (g : ℕ → State → Fin S → ℝ) (s₀ : State),
      0 < d ∧ 0 < p ∧ Fintype.card State ≤ 2 ^ (d * p) ∧
      (∀ t s j, 0 ≤ g t s j) ∧ (∀ t s, ∑ j : Fin S, g t s j = 1) ∧
      VocabFiniteStateRecurrentHighProbConvergence S k β ε (by omega) h g s₀ := by
  obtain ⟨State, instF, _, h, g, s₀, hg0, hg1, hHP⟩ :=
    exists_high_prob_vocabFiniteStateRecurrent_witness (by omega : 0 < S) hk hβ hε0
  refine ⟨State, instF, 1, Fintype.card State, h, g, s₀, zero_lt_one, Fintype.card_pos,
    ?_, hg0, hg1, hHP⟩
  rw [one_mul]; exact Nat.lt_two_pow_self.le

end Papers.arxiv_2502_10178
